import React, { useState, useEffect, useMemo, useRef } from 'react';
import { initializeApp, getApps, getApp } from 'firebase/app';
import {
  getAuth,
  RecaptchaVerifier,
  signInWithPhoneNumber,
} from 'firebase/auth';
import {
  Shield, Lock, Unlock, Eye, EyeOff, Phone, KeyRound, Sparkles,
  Users, Camera, MessageSquareHeart, Calendar, BarChart3, BookOpen,
  Gamepad2, Settings, LogOut, Moon, Sun, Globe, Search,
  ArrowUpDown, Plus, Trash2, CheckCircle2, AlertCircle, X,
  Heart, Laugh, Flame, Crown, UserCheck,
  Smartphone, Download, RefreshCw, Activity, Bell, Share2,
  ChevronRight, Check, ShieldAlert, Terminal
} from 'lucide-react';

// ==========================================
// 1. FIREBASE INITIALIZATION (SINGLETON)
// ==========================================
const firebaseConfig = {
  apiKey: "AIzaSyCc7n6uoUY9xxWSb-BXNu382PamkWTeT28",
  authDomain: "sahodarayo-b49d3.firebaseapp.com",
  projectId: "sahodarayo-b49d3",
  storageBucket: "sahodarayo-b49d3.firebasestorage.app",
  messagingSenderId: "1015024839427",
  appId: "1:1015024839427:web:46d33623848749da4a1736",
  measurementId: "G-439K1DRMPM",
};

const firebaseApp = getApps().length ? getApp() : initializeApp(firebaseConfig);
const firebaseAuth = getAuth(firebaseApp);

// ==========================================
// 2. SAFE ENVIRONMENT, STORAGE & CRYPTO HELPERS
// ==========================================
const hasWindow = typeof window !== 'undefined';
const hasDocument = typeof document !== 'undefined';

const safeGetStorage = (key, fallback = null) => {
  if (!hasWindow) return fallback;
  try {
    const raw = window.localStorage.getItem(key);
    if (raw === null) return fallback;
    return JSON.parse(raw);
  } catch {
    return fallback;
  }
};

const safeSetStorage = (key, value) => {
  if (!hasWindow) return false;
  try {
    window.localStorage.setItem(key, JSON.stringify(value));
    return true;
  } catch {
    return false;
  }
};

const safeRemoveStorage = (key) => {
  if (!hasWindow) return;
  try {
    window.localStorage.removeItem(key);
  } catch {
    // Ignore storage restriction errors
  }
};

// Pure-JS FIPS 180-4 SHA-256 fallback (works in non-HTTPS / sandboxed contexts)
function sha256Sync(ascii) {
  function rightRotate(value, amount) {
    return (value >>> amount) | (value << (32 - amount));
  }
  const mathPow = Math.pow;
  const maxWord = mathPow(2, 32);
  let result = '';
  const words = [];
  const asciiBitLength = ascii.length * 8;

  let hash = (sha256Sync.h = sha256Sync.h || []);
  const k = (sha256Sync.k = sha256Sync.k || []);
  let primeCounter = k.length;

  const isComposite = {};
  for (let candidate = 2; primeCounter < 64; candidate++) {
    if (!isComposite[candidate]) {
      for (let i = 0; i < 313; i += candidate) {
        isComposite[i] = candidate;
      }
      hash[primeCounter] = (mathPow(candidate, 0.5) * maxWord) | 0;
      k[primeCounter++] = (mathPow(candidate, 1 / 3) * maxWord) | 0;
    }
  }

  let msg = ascii + '\x80';
  while ((msg.length % 64) - 56) msg += '\x00';
  for (let i = 0; i < msg.length; i++) {
    const j = msg.charCodeAt(i);
    if (j >> 8) return '';
    words[i >> 2] |= j << (((3 - i) % 4) * 8);
  }
  words[words.length] = (asciiBitLength / maxWord) | 0;
  words[words.length] = asciiBitLength;

  for (let j = 0; j < words.length; ) {
    const w = words.slice(j, (j += 16));
    const oldHash = hash.slice(0);
    for (let i = 0; i < 64; i++) {
      if (i >= 16) {
        const s0 = rightRotate(w[i - 15], 7) ^ rightRotate(w[i - 15], 18) ^ (w[i - 15] >>> 3);
        const s1 = rightRotate(w[i - 2], 17) ^ rightRotate(w[i - 2], 19) ^ (w[i - 2] >>> 10);
        w[i] = (w[i - 16] + s0 + w[i - 7] + s1) | 0;
      }
      const ch = (hash[4] & hash[5]) ^ (~hash[4] & hash[6]);
      const maj = (hash[0] & hash[1]) ^ (hash[0] & hash[2]) ^ (hash[1] & hash[2]);
      const sigma0 = rightRotate(hash[0], 2) ^ rightRotate(hash[0], 13) ^ rightRotate(hash[0], 22);
      const sigma1 = rightRotate(hash[4], 6) ^ rightRotate(hash[4], 11) ^ rightRotate(hash[4], 25);
      const t1 = (hash[7] + sigma1 + ch + k[i] + (w[i] || 0)) | 0;
      const t2 = (sigma0 + maj) | 0;

      hash = [
        (t1 + t2) | 0,
        hash[0],
        hash[1],
        hash[2],
        (hash[3] + t1) | 0,
        hash[4],
        hash[5],
        hash[6],
      ];
    }
    for (let i = 0; i < 8; i++) {
      hash[i] = (hash[i] + oldHash[i]) | 0;
    }
  }

  for (let i = 0; i < 8; i++) {
    for (let j = 3; j + 1; j--) {
      const b = (hash[i] >> (j * 8)) & 255;
      result += (b < 16 ? '0' : '') + b.toString(16);
    }
  }
  return result;
}

async function computeSha256(input) {
  const clean = String(input ?? '');
  if (hasWindow && window.crypto && window.crypto.subtle && typeof TextEncoder !== 'undefined') {
    try {
      const data = new TextEncoder().encode(clean);
      const digest = await window.crypto.subtle.digest('SHA-256', data);
      return Array.from(new Uint8Array(digest))
        .map((b) => b.toString(16).padStart(2, '0'))
        .join('');
    } catch {
      return sha256Sync(clean);
    }
  }
  return sha256Sync(clean);
}

// Verified SHA-256 digests (no plaintext passwords embedded in source)
const GROUP_PASS_HASH = 'ccaa0f3c083400a988101c109c9b2e557eb52f8c503393e3f95d57d5e8d95b59';
const DEV_PASS_HASH = '26f73e9e4a1f62e2988d8f0c85da2bc3b5b92045b18c06dc5a8d7e58c5690762';

const DEFAULT_GROUP_PHOTO = './1000455631.jpg';

const FALLBACK_AVATAR_SVG =
  'data:image/svg+xml;utf8,' +
  encodeURIComponent(
    `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 120 120"><defs><linearGradient id="g" x1="0" y1="0" x2="1" y2="1"><stop offset="0%" stop-color="#0ea5e9"/><stop offset="100%" stop-color="#0f172a"/></linearGradient></defs><rect width="120" height="120" rx="60" fill="url(#g)"/><circle cx="60" cy="46" r="20" fill="#e0f2fe" opacity="0.95"/><path d="M24 102c6-20 22-30 36-30s30 10 36 30" fill="#e0f2fe" opacity="0.95"/></svg>`
  );

// Normalize local 07xxxxxxxx or 947xxxxxxxx to local 07xxxxxxxx for member lookup
const normalizeLocalPhone = (raw) => {
  const digits = String(raw || '').replace(/\D/g, '');
  if (digits.startsWith('94') && digits.length >= 11) {
    return '0' + digits.slice(2);
  }
  return digits;
};

// Convert Sri Lankan number (e.g., "0712102883") to E.164 ("+94712102883")
const toE164SriLanka = (raw) => {
  const trimmed = String(raw || '').trim();
  if (trimmed.startsWith('+')) {
    const plusDigits = '+' + trimmed.slice(1).replace(/\D/g, '');
    return /^\+[1-9]\d{6,14}$/.test(plusDigits) ? plusDigits : '';
  }
  const digits = trimmed.replace(/\D/g, '');
  if (/^0\d{9}$/.test(digits)) {
    return '+94' + digits.slice(1);
  }
  if (/^94\d{9}$/.test(digits)) {
    return '+' + digits;
  }
  if (/^7\d{8}$/.test(digits)) {
    return '+94' + digits;
  }
  return '';
};

// ==========================================
// 3. INITIAL DATA (11 MEMBERS — NO CHUTI PUTHA / NO YOU)
// ==========================================
const INITIAL_MEMBERS = [
  {
    id: 'm-pamithu',
    name: 'Pamithu',
    role: 'Main Admin',
    tier: 'MAIN_ADMIN',
    phone: '0701591383',
    bio: 'Main group administrator keeping SAHODARAYO united and active.',
    avatar: '',
    status: 'online',
    active: true,
    joined: '2022-01-15',
  },
  {
    id: 'm-sasmitha',
    name: 'Sasmitha',
    role: 'Developer, Designer & Admin',
    tier: 'SUPER_ADMIN',
    phone: '0712102883',
    bio: 'Founder, Developer, Designer & Super Admin of the SAHODARAYO platform.',
    avatar: '',
    status: 'online',
    active: true,
    joined: '2022-01-15',
  },
  {
    id: 'm-gihan',
    name: 'Gihan',
    role: 'Member',
    tier: 'MEMBER',
    phone: '0767050185',
    bio: 'Brotherhood energy, calm vibes, and unforgettable hangouts.',
    avatar: '',
    status: 'online',
    active: true,
    joined: '2022-02-10',
  },
  {
    id: 'm-indushan',
    name: 'Janindu / Indushan',
    role: 'Member',
    tier: 'MEMBER',
    phone: '0743512823',
    bio: 'Always down for spontaneous plans and late-night laughs.',
    avatar: '',
    status: 'away',
    active: true,
    joined: '2022-02-14',
  },
  {
    id: 'm-keshan',
    name: 'Keshan',
    role: 'Member',
    tier: 'MEMBER',
    phone: '0766052686',
    bio: 'Real memories built day after day with the crew.',
    avatar: '',
    status: 'online',
    active: true,
    joined: '2022-03-01',
  },
  {
    id: 'm-meta-ai',
    name: 'Meta AI',
    role: 'Member',
    tier: 'MEMBER',
    phone: '',
    bio: 'Group chat assistant & trivia spark for SAHODARAYO.',
    avatar: '',
    status: 'online',
    active: true,
    joined: '2024-05-01',
  },
  {
    id: 'm-navindu',
    name: 'Navindu',
    role: 'Member',
    tier: 'MEMBER',
    phone: '0740584669',
    bio: 'High spirits, bold moves, and loyal brotherhood.',
    avatar: '',
    status: 'online',
    active: true,
    joined: '2022-03-19',
  },
  {
    id: 'm-sula',
    name: 'Sula',
    role: 'Member',
    tier: 'MEMBER',
    phone: '0778581203',
    bio: 'Core member bringing humor and warmth to every moment.',
    avatar: '',
    status: 'away',
    active: true,
    joined: '2022-04-04',
  },
  {
    id: 'm-tharindu',
    name: 'Tharindu',
    role: 'Member',
    tier: 'MEMBER',
    phone: '0742186750',
    bio: 'Through every season, SAHODARAYO stands strong.',
    avatar: '',
    status: 'online',
    active: true,
    joined: '2022-04-22',
  },
  {
    id: 'm-yanusha',
    name: 'Yanusha',
    role: 'Member',
    tier: 'MEMBER',
    phone: '0769612925',
    bio: 'Fast energy, sharp jokes, and lifelong friendship.',
    avatar: '',
    status: 'online',
    active: true,
    joined: '2022-05-11',
  },
  {
    id: 'm-mathee',
    name: '~ MATHEE',
    role: 'Member',
    tier: 'MEMBER',
    phone: '0768497593',
    bio: 'Classic SAHODARAYO brother with endless stories.',
    avatar: '',
    status: 'online',
    active: true,
    joined: '2022-06-02',
  },
];

const INITIAL_MEMORIES = [
  {
    id: 'mem-1',
    title: 'White Day Brotherhood Snapshot',
    date: '2025-02-14',
    caption: 'Standing together in white — One Group. Endless Memories.',
    image: DEFAULT_GROUP_PHOTO,
    uploadedBy: 'Sasmitha',
    special: true,
  },
  {
    id: 'mem-2',
    title: 'Golden Afternoon Hangout',
    date: '2025-07-20',
    caption: 'Sunlit laughs and stories that never get old.',
    image: DEFAULT_GROUP_PHOTO,
    uploadedBy: 'Pamithu',
    special: true,
  },
];

const INITIAL_WALL = [
  {
    id: 'w-1',
    author: 'Pamithu',
    message: 'Welcome to the SAHODARAYO private space! Keep the bond strong and respect everyone.',
    timestamp: '2026-11-10 09:30',
    reactions: { heart: 8, laugh: 3, fire: 6 },
  },
  {
    id: 'w-2',
    author: 'Sasmitha',
    message: 'Not just friends. A lifetime of memories. Drop your favorite moments and plans here!',
    timestamp: '2026-11-12 18:15',
    reactions: { heart: 10, laugh: 4, fire: 7 },
  },
];

const INITIAL_EVENTS = [
  {
    id: 'ev-1',
    title: 'SAHODARAYO Annual Reunion',
    date: '2027-01-15T16:00',
    description: 'Full crew meetup, photos, dinner, and memory vault updates.',
    image: DEFAULT_GROUP_PHOTO,
    createdBy: 'Pamithu',
  },
  {
    id: 'ev-2',
    title: 'Evening Hangout & Games Night',
    date: '2026-12-27T17:30',
    description: 'Casual hangout, laughter, and group challenges.',
    image: '',
    createdBy: 'Sasmitha',
  },
];

const INITIAL_POLLS = [
  {
    id: 'poll-1',
    question: 'Next SAHODARAYO meetup vibe?',
    options: [
      { id: 'o1', label: 'Beach / Sunset Hangout', votes: 5 },
      { id: 'o2', label: 'Food & Cafe Hopping', votes: 4 },
      { id: 'o3', label: 'Outdoor Sports & Fun Zone', votes: 3 },
    ],
    active: true,
  },
];

const INITIAL_GUESTBOOK = [
  {
    id: 'gb-1',
    name: 'Pamithu',
    message: 'Proud to stand with every single brother in SAHODARAYO.',
    time: '2026-10-05 14:20',
  },
  {
    id: 'gb-2',
    name: 'Sasmitha',
    message: 'Built with care for our brothers — forever SAHODARAYO.',
    time: '2026-10-06 20:05',
  },
];

const INITIAL_ANNOUNCEMENTS = [
  {
    id: 'ann-1',
    title: 'Private Community Vault Live',
    body: 'Members can sign in via verified phone OTP or group passkey, while Sasmitha has exclusive Developer Access.',
    date: '2026-12-01',
    author: 'Sasmitha',
  },
];

const INITIAL_CONFIG = {
  groupName: 'SAHODARAYO',
  tagline: 'One Group. Endless Memories.',
  siteTitle: 'SAHODARAYO — Private Friends Community',
  description: 'A private social network, community dashboard, and digital memory book for close friends.',
  welcomeMessage: 'Not just friends. A lifetime of memories.',
  footerText: 'SAHODARAYO • One Group. Endless Memories.',
  developerCredit: 'Designed & Developed by Sasmitha',
  groupPhoto: DEFAULT_GROUP_PHOTO,
  anniversaryDate: '2022-01-15',
  accentColor: '#0284c7',
  maintenanceMode: false,
};

const QUOTES = [
  { en: 'True brothers turn ordinary days into lifelong stories.', si: 'සැබෑ සහෝදරයන් සාමාන්‍ය දින පවා ජීවිත කාලය පුරා මතක තියෙන කතා බවට පත් කරයි.' },
  { en: 'Not just friends. A lifetime of memories.', si: 'හුදෙක් මිතුරන් පමණක් නොවේ — ජීවිත කාලයක මතකයන්ය.' },
  { en: 'One group, unbreakable loyalty, endless laughter.', si: 'එකම කණ්ඩායමක්, නොබිඳෙන විශ්වාසයක්, නිමක් නැති සිනහවක්.' },
  { en: 'Distance never dims a real brotherhood.', si: 'දුරස්ථභාවය කවදාවත් සැබෑ සහෝදරත්වය අඩු නොකරයි.' },
];

const FUNNY_QUESTIONS = [
  { en: 'Who takes the longest to reply in the group chat?', si: 'Group chat එකේ reply කරන්න වැඩිම වෙලාවක් ගන්නේ කවුද?' },
  { en: 'Who is always the last to arrive at a meetup?', si: 'Meetup එකකට හැමදාම අන්තිමට එන්නේ කවුද?' },
  { en: 'Who laughs hardest at their own joke?', si: 'තමන් කියන joke එකට වැඩියෙන්ම හිනාවෙන්නේ කවුද?' },
];

const WOULD_YOU_RATHER = [
  { en: 'Have a surprise road trip tomorrow OR a movie marathon all weekend?', si: 'හෙට හදිසි road trip එකක්ද නැත්නම් සති අන්තයේම movie marathon එකක්ද?' },
  { en: 'Eat street food together every Friday OR host a rooftop BBQ?', si: 'සෑම සිකුරාදාවකම street food කන්නද නැත්නම් rooftop BBQ එකක් කරන්නද?' },
];

const CHALLENGES = [
  { en: 'Drop a 3-word tribute to another member on the Friendship Wall.', si: 'Friendship Wall එකේ තවත් සාමාජිකයෙකුට වචන 3ක ප්‍රශංසාවක් ලියන්න.' },
  { en: 'Share an old photo or caption in Memories with today’s date.', si: 'අද දිනය සමඟ පැරණි ඡායාරූපයක් හෝ විස්තරයක් Memories වෙත එක් කරන්න.' },
  { en: 'Create a fun poll for the next group hangout.', si: 'ඊළඟ group hangout එක ගැන රසවත් poll එකක් සාදන්න.' },
];

const I18N = {
  en: {
    brand: 'SAHODARAYO',
    slogan: 'One Group. Endless Memories.',
    notJustFriends: 'Not just friends. A lifetime of memories.',
    loginTitle: 'Private Community Gate',
    loginSub: 'Enter with your registered phone OTP, group password, or Sasmitha’s Developer Access.',
    tabPhone: 'Member Phone OTP',
    tabGroup: 'Group Password',
    tabDev: '< DEVELOPER ACCESS >',
    phoneLabel: 'Registered Phone Number',
    phonePlaceholder: 'e.g. 0712102883',
    sendOtp: 'Send SMS OTP',
    sendingOtp: 'Sending SMS...',
    otpLabel: '6-Digit SMS Verification Code',
    otpPlaceholder: 'Enter 6-digit SMS code',
    verifyLogin: 'Verify & Enter',
    verifyingOtp: 'Verifying Code...',
    resendOtp: 'Resend / Change Number',
    rememberDevice: 'Remember This Device (Trusted Session)',
    groupPassLabel: 'Group Password',
    groupPassPlaceholder: 'Enter group password',
    unlockGroup: 'Enter SAHODARAYO',
    devTitle: 'Sasmitha Developer Mode',
    devSub: 'Exclusive Super Admin authentication (Founder / Developer / Designer). No phone or OTP required.',
    devPassLabel: 'Developer Password',
    devPassPlaceholder: 'Enter developer password',
    enterDev: 'Enter Developer Mode',
    logout: 'Logout',
    home: 'Home',
    members: 'Members',
    memories: 'Memories',
    wall: 'Friendship Wall',
    events: 'Events',
    polls: 'Polls',
    fun: 'Fun Zone',
    settings: 'Settings',
    devPanel: 'Developer Panel',
    totalMembers: 'Total Members',
    onlineNow: 'Online Now',
    memoriesCount: 'Memories',
    upcomingEvents: 'Upcoming Events',
    daysTogether: 'Days of Brotherhood',
  },
  si: {
    brand: 'SAHODARAYO',
    slogan: 'එකම කණ්ඩායමක්. නිමක් නැති මතකයන්.',
    notJustFriends: 'හුදෙක් මිතුරන් පමණක් නොවේ — ජීවිත කාලයක මතකයන්ය.',
    loginTitle: 'පෞද්ගලික ප්‍රවේශ දොරටුව',
    loginSub: 'ලියාපදිංචි දුරකථන OTP, සමූහ මුරපදය හෝ Sasmitha ගේ Developer Access මගින් ඇතුළු වන්න.',
    tabPhone: 'දුරකථන OTP',
    tabGroup: 'සමූහ මුරපදය',
    tabDev: '< DEVELOPER ACCESS >',
    phoneLabel: 'ලියාපදිංචි දුරකථන අංකය',
    phonePlaceholder: 'උදා: 0712102883',
    sendOtp: 'SMS OTP යවන්න',
    sendingOtp: 'SMS යවමින්...',
    otpLabel: 'ඉලක්කම් 6ක SMS සත්‍යාපන කේතය',
    otpPlaceholder: 'SMS කේතය ඇතුළත් කරන්න',
    verifyLogin: 'සත්‍යාපනය කර ඇතුළු වන්න',
    verifyingOtp: 'සත්‍යාපනය කරමින්...',
    resendOtp: 'නැවත යවන්න / අංකය වෙනස් කරන්න',
    rememberDevice: 'මෙම උපාංගය මතක තබා ගන්න',
    groupPassLabel: 'සමූහ මුරපදය',
    groupPassPlaceholder: 'සමූහ මුරපදය ඇතුළත් කරන්න',
    unlockGroup: 'SAHODARAYO වෙත යන්න',
    devTitle: 'Sasmitha Developer Mode',
    devSub: 'Super Admin සුවිශේෂී ප්‍රවේශය (Founder / Developer / Designer). දුරකථන හෝ OTP අවශ්‍ය නොවේ.',
    devPassLabel: 'Developer මුරපදය',
    devPassPlaceholder: 'Developer මුරපදය ඇතුළත් කරන්න',
    enterDev: 'Developer Mode විවෘත කරන්න',
    logout: 'ඉවත් වන්න',
    home: 'මුල් පිටුව',
    members: 'සාමාජිකයින්',
    memories: 'මතකයන්',
    wall: 'මිතුරු පුවරුව',
    events: 'සිදුවීම්',
    polls: 'ඡන්ද විමසීම්',
    fun: 'විනෝද කලාපය',
    settings: 'සැකසුම්',
    devPanel: 'Developer Panel',
    totalMembers: 'මුළු සාමාජිකයින්',
    onlineNow: 'දැන් Online',
    memoriesCount: 'මතකයන්',
    upcomingEvents: 'ඉදිරි සිදුවීම්',
    daysTogether: 'සහෝදරත්වයේ දින',
  },
};

// ==========================================
// 4. ERROR BOUNDARY
// ==========================================
class ErrorBoundary extends React.Component {
  constructor(props) {
    super(props);
    this.state = { hasError: false, errorMessage: '' };
  }
  static getDerivedStateFromError(error) {
    return { hasError: true, errorMessage: error?.message || 'Unexpected rendering error' };
  }
  handleReset = () => {
    this.setState({ hasError: false, errorMessage: '' });
  };
  render() {
    if (this.state.hasError) {
      return (
        <div className="min-h-screen flex items-center justify-center bg-slate-950 text-sky-50 p-6">
          <div className="max-w-md w-full rounded-3xl bg-slate-900/90 border border-sky-400/30 p-6 text-center shadow-2xl">
            <ShieldAlert className="w-12 h-12 text-sky-400 mx-auto mb-3" />
            <h2 className="text-xl font-bold mb-2">SAHODARAYO Recovery Mode</h2>
            <p className="text-sm text-sky-200/80 mb-5">{this.state.errorMessage}</p>
            <button
              onClick={this.handleReset}
              className="px-5 py-2.5 rounded-xl bg-sky-500 hover:bg-sky-400 text-slate-950 font-semibold transition"
            >
              Reload Interface
            </button>
          </div>
        </div>
      );
    }
    return this.props.children;
  }
}

// ==========================================
// 5. LOGIN SCREEN COMPONENT (REAL FIREBASE PHONE OTP + GROUP + DEV)
// ==========================================
function LoginGate({
  config,
  members,
  lang,
  setLang,
  darkMode,
  setDarkMode,
  trustedSessions,
  onLoginSuccess,
  onLogActivity,
}) {
  const t = I18N[lang] || I18N.en;
  const [activeTab, setActiveTab] = useState('phone'); // 'phone' | 'group' | 'dev'

  // Firebase Phone OTP state
  const [phoneInput, setPhoneInput] = useState('');
  const [matchedMember, setMatchedMember] = useState(null);
  const [targetE164, setTargetE164] = useState('');
  const [otpSent, setOtpSent] = useState(false);
  const [confirmationResult, setConfirmationResult] = useState(null);
  const [otpInput, setOtpInput] = useState('');
  const [sendingOtp, setSendingOtp] = useState(false);
  const [verifyingOtp, setVerifyingOtp] = useState(false);
  const [rememberDevice, setRememberDevice] = useState(true);

  const recaptchaVerifierRef = useRef(null);
  const recaptchaContainerRef = useRef(null);

  // Group password state
  const [groupPassword, setGroupPassword] = useState('');
  const [showGroupPass, setShowGroupPass] = useState(false);

  // Developer password state
  const [devPassword, setDevPassword] = useState('');
  const [showDevPass, setShowDevPass] = useState(false);

  const [errorMsg, setErrorMsg] = useState('');
  const [infoMsg, setInfoMsg] = useState('');
  const [shake, setShake] = useState(false);
  const [unlockAnim, setUnlockAnim] = useState(false);
  const [rateLimit, setRateLimit] = useState(() =>
    safeGetStorage('sahodaray_rate_limit', { count: 0, lockUntil: 0 })
  );

  const clearRecaptcha = () => {
    if (recaptchaVerifierRef.current) {
      try {
        recaptchaVerifierRef.current.clear();
      } catch {
        // Ignore clear errors
      }
      recaptchaVerifierRef.current = null;
    }
    if (recaptchaContainerRef.current) {
      recaptchaContainerRef.current.innerHTML = '';
    }
  };

  useEffect(() => {
    return () => {
      clearRecaptcha();
    };
  }, []);

  const ensureRecaptchaVerifier = () => {
    if (!recaptchaContainerRef.current) {
      throw new Error('reCAPTCHA container is not mounted.');
    }
    if (!recaptchaVerifierRef.current) {
      recaptchaVerifierRef.current = new RecaptchaVerifier(
        firebaseAuth,
        recaptchaContainerRef.current,
        {
          size: 'normal',
          callback: () => {
            setErrorMsg('');
          },
          'expired-callback': () => {
            setErrorMsg(
              lang === 'si'
                ? 'reCAPTCHA කාලය ඉකුත් විය. නැවත උත්සාහ කරන්න.'
                : 'reCAPTCHA expired. Please complete it again.'
            );
          },
        }
      );
    }
    return recaptchaVerifierRef.current;
  };

  const triggerError = (msg) => {
    setErrorMsg(msg);
    setInfoMsg('');
    setShake(true);
    setTimeout(() => setShake(false), 450);
  };

  const checkRateLimit = () => {
    const now = Date.now();
    if (rateLimit.lockUntil && now < rateLimit.lockUntil) {
      const secs = Math.ceil((rateLimit.lockUntil - now) / 1000);
      triggerError(
        lang === 'si'
          ? `උත්සාහයන් වැඩියි. තත්පර ${secs}කින් නැවත උත්සාහ කරන්න.`
          : `Too many attempts. Please wait ${secs}s before trying again.`
      );
      return false;
    }
    return true;
  };

  const recordFailedAttempt = () => {
    const now = Date.now();
    const nextCount = (rateLimit.lockUntil && now > rateLimit.lockUntil ? 0 : rateLimit.count) + 1;
    const updated =
      nextCount >= 5
        ? { count: 0, lockUntil: now + 30000 }
        : { count: nextCount, lockUntil: 0 };
    setRateLimit(updated);
    safeSetStorage('sahodaray_rate_limit', updated);
  };

  const completeAuth = (sessionData) => {
    clearRecaptcha();
    safeSetStorage('sahodaray_rate_limit', { count: 0, lockUntil: 0 });
    setUnlockAnim(true);
    setTimeout(() => {
      onLoginSuccess(sessionData);
    }, 550);
  };

  const mapFirebaseAuthError = (err) => {
    const code = err?.code || '';
    if (code === 'auth/invalid-phone-number') {
      return lang === 'si'
        ? 'දුරකථන අංකයේ ආකෘතිය වැරදියි (උදා: 0712102883).'
        : 'Invalid phone number format. Use a valid Sri Lankan number such as 0712102883.';
    }
    if (code === 'auth/too-many-requests' || code === 'auth/quota-exceeded') {
      return lang === 'si'
        ? 'SMS සීමාව ඉක්මවා ඇත හෝ ඉල්ලීම් වැඩියි. පසුව උත්සාහ කරන්න.'
        : 'SMS quota exceeded or too many requests. Please try again later.';
    }
    if (code === 'auth/captcha-check-failed' || code === 'auth/invalid-app-credential') {
      return lang === 'si'
        ? 'reCAPTCHA සත්‍යාපනය අසාර්ථක විය. නැවත උත්සාහ කරන්න.'
        : 'reCAPTCHA verification failed. Please refresh the check and try again.';
    }
    if (code === 'auth/network-request-failed') {
      return lang === 'si'
        ? 'ජාල සම්බන්ධතා දෝෂයක්. අන්තර්ජාල සම්බන්ධතාව පරීක්ෂා කරන්න.'
        : 'Network error while contacting Firebase. Check your connection and try again.';
    }
    if (code === 'auth/invalid-verification-code') {
      return lang === 'si'
        ? 'SMS සත්‍යාපන කේතය වැරදියි. නැවත පරීක්ෂා කරන්න.'
        : 'Incorrect SMS verification code. Please check your message and try again.';
    }
    if (code === 'auth/code-expired') {
      return lang === 'si'
        ? 'SMS කේතයේ කාලය ඉකුත් වී ඇත. නව කේතයක් ඉල්ලන්න.'
        : 'Verification code has expired. Please request a new SMS code.';
    }
    return err?.message || (lang === 'si' ? 'සත්‍යාපනය අසාර්ථක විය.' : 'Authentication failed.');
  };

  const handleSendOtp = async (e) => {
    e.preventDefault();
    if (sendingOtp || verifyingOtp) return;
    if (!checkRateLimit()) return;

    const e164 = toE164SriLanka(phoneInput);
    const localNorm = normalizeLocalPhone(e164 || phoneInput);

    if (!e164) {
      recordFailedAttempt();
      triggerError(
        lang === 'si'
          ? 'කරුණාකර වලංගු ශ්‍රී ලාංකික දුරකථන අංකයක් ඇතුළත් කරන්න (උදා: 0712102883).'
          : 'Please enter a valid Sri Lankan phone number (e.g., 0712102883).'
      );
      return;
    }

    const found = members.find(
      (m) => m.phone && normalizeLocalPhone(m.phone) === localNorm
    );

    if (!found) {
      recordFailedAttempt();
      triggerError(
        lang === 'si'
          ? 'මෙම දුරකථන අංකය SAHODARAYO සාමාජික ලැයිස්තුවේ ලියාපදිංචි වී නැත.'
          : 'This phone number is not registered in the SAHODARAYO member list.'
      );
      return;
    }

    if (found.active === false) {
      triggerError(
        lang === 'si'
          ? 'මෙම ගිණුම තාවකාලිකව අක්‍රිය කර ඇත.'
          : 'This member account is currently disabled.'
      );
      return;
    }

    const existingTrusted = trustedSessions.find(
      (s) => s.memberId === found.id && !s.revoked && (!s.expiresAt || s.expiresAt > Date.now())
    );
    if (existingTrusted) {
      onLogActivity(`Trusted device login: ${found.name}`);
      completeAuth({
        memberId: found.id,
        name: found.name,
        role: found.role,
        tier: found.tier || 'MEMBER',
        isDeveloper: found.tier === 'SUPER_ADMIN',
        method: 'trusted-device',
        trustedSessionId: existingTrusted.id,
        loginAt: Date.now(),
      });
      return;
    }

    setSendingOtp(true);
    setErrorMsg('');
    setInfoMsg('');

    try {
      const appVerifier = ensureRecaptchaVerifier();
      const result = await signInWithPhoneNumber(firebaseAuth, e164, appVerifier);
      setConfirmationResult(result);
      setMatchedMember(found);
      setTargetE164(e164);
      setOtpSent(true);
      setOtpInput('');
      setInfoMsg(
        lang === 'si'
          ? `SMS සත්‍යාපන කේතයක් ${e164} වෙත යවන ලදී.`
          : `SMS verification code sent to ${e164}.`
      );
    } catch (err) {
      recordFailedAttempt();
      clearRecaptcha();
      triggerError(mapFirebaseAuthError(err));
    } finally {
      setSendingOtp(false);
    }
  };

  const handleVerifyOtp = async (e) => {
    e.preventDefault();
    if (verifyingOtp || sendingOtp) return;
    if (!checkRateLimit()) return;

    const code = otpInput.trim();
    if (!confirmationResult || !matchedMember) {
      triggerError(
        lang === 'si'
          ? 'පළමුව SMS OTP කේතයක් ඉල්ලන්න.'
          : 'Please request an SMS verification code first.'
      );
      return;
    }

    if (!/^\d{6}$/.test(code)) {
      triggerError(
        lang === 'si'
          ? 'කරුණාකර ඉලක්කම් 6ක SMS කේතය ඇතුළත් කරන්න.'
          : 'Please enter the 6-digit SMS verification code.'
      );
      return;
    }

    setVerifyingOtp(true);
    setErrorMsg('');

    try {
      const credential = await confirmationResult.confirm(code);
      const verifiedPhone = credential?.user?.phoneNumber || '';
      const expectedE164 = targetE164 || toE164SriLanka(matchedMember.phone);

      if (!verifiedPhone || (expectedE164 && verifiedPhone !== expectedE164)) {
        recordFailedAttempt();
        triggerError(
          lang === 'si'
            ? 'සත්‍යාපනය කළ දුරකථන අංකය ලියාපදිංචි සාමාජික අංකයට නොගැලපේ.'
            : 'Verified phone number does not match the registered member account.'
        );
        return;
      }

      const deviceId = 'dev-' + Math.random().toString(36).slice(2, 10);
      onLogActivity(
        `Firebase SMS OTP login: ${matchedMember.name}${rememberDevice ? ' (Trusted Device)' : ''}`
      );
      completeAuth({
        memberId: matchedMember.id,
        name: matchedMember.name,
        role: matchedMember.role,
        tier: matchedMember.tier || 'MEMBER',
        isDeveloper: matchedMember.tier === 'SUPER_ADMIN',
        method: 'firebase-phone-otp',
        verifiedPhone,
        rememberDevice,
        deviceId,
        deviceLabel: hasWindow ? navigator.userAgent.slice(0, 42) : 'Web Device',
        loginAt: Date.now(),
      });
    } catch (err) {
      recordFailedAttempt();
      triggerError(mapFirebaseAuthError(err));
    } finally {
      setVerifyingOtp(false);
    }
  };

  const resetPhoneOtpFlow = () => {
    setOtpSent(false);
    setConfirmationResult(null);
    setMatchedMember(null);
    setTargetE164('');
    setOtpInput('');
    setErrorMsg('');
    setInfoMsg('');
    clearRecaptcha();
  };

  const handleGroupLogin = async (e) => {
    e.preventDefault();
    if (!checkRateLimit()) return;
    const digest = await computeSha256(groupPassword.trim());
    if (digest === GROUP_PASS_HASH) {
      onLogActivity('Unlocked via Group Password');
      completeAuth({
        memberId: null,
        name: 'SAHODARAYO Member',
        role: 'Member',
        tier: 'MEMBER',
        isDeveloper: false,
        method: 'group-password',
        loginAt: Date.now(),
      });
    } else {
      recordFailedAttempt();
      triggerError(
        lang === 'si' ? 'සමූහ මුරපදය වැරදියි.' : 'Incorrect group password. Please try again.'
      );
    }
  };

  const handleDevLogin = async (e) => {
    e.preventDefault();
    if (!checkRateLimit()) return;
    const digest = await computeSha256(devPassword.trim());
    if (digest === DEV_PASS_HASH) {
      const sasmitha = members.find((m) => m.id === 'm-sasmitha') || {
        id: 'm-sasmitha',
        name: 'Sasmitha',
        role: 'Developer, Designer & Admin',
        tier: 'SUPER_ADMIN',
      };
      onLogActivity('Sasmitha entered Exclusive Developer Mode');
      completeAuth({
        memberId: sasmitha.id,
        name: 'Sasmitha',
        role: 'Founder • Developer • Designer • Super Admin',
        tier: 'SUPER_ADMIN',
        isDeveloper: true,
        method: 'developer-access',
        loginAt: Date.now(),
      });
    } else {
      recordFailedAttempt();
      triggerError(
        lang === 'si'
          ? 'Developer මුරපදය වැරදියි.'
          : 'Incorrect Developer password. Access denied.'
      );
    }
  };

  return (
    <div
      className={`min-h-screen relative overflow-hidden flex flex-col justify-between p-4 sm:p-6 transition-all duration-500 ${
        unlockAnim ? 'opacity-0 scale-105' : 'opacity-100 scale-100'
      } ${
        darkMode
          ? 'bg-gradient-to-br from-slate-950 via-sky-950 to-slate-900 text-sky-50'
          : 'bg-gradient-to-br from-sky-100 via-cyan-50 to-sky-200 text-slate-900'
      }`}
    >
      <div className="pointer-events-none absolute -top-24 -left-24 w-80 h-80 rounded-full bg-sky-400/20 blur-3xl animate-pulse" />
      <div className="pointer-events-none absolute -bottom-24 -right-24 w-96 h-96 rounded-full bg-cyan-400/20 blur-3xl animate-pulse" />

      <div className="relative z-10 flex items-center justify-between max-w-4xl w-full mx-auto">
        <div className="flex items-center gap-2.5">
          <img
            src={config.groupPhoto || DEFAULT_GROUP_PHOTO}
            alt="SAHODARAYO"
            onError={(e) => {
              e.currentTarget.src = FALLBACK_AVATAR_SVG;
            }}
            className="w-10 h-10 rounded-full object-cover ring-2 ring-sky-400 shadow-md"
          />
          <div>
            <span className="font-extrabold tracking-wide text-sm sm:text-base block leading-tight">
              {config.groupName}
            </span>
            <span className="text-[11px] opacity-75">{config.tagline}</span>
          </div>
        </div>

        <div className="flex items-center gap-2">
          <button
            type="button"
            onClick={() => setLang(lang === 'en' ? 'si' : 'en')}
            className={`px-3 py-1.5 rounded-xl text-xs font-bold flex items-center gap-1.5 border backdrop-blur-md transition ${
              darkMode
                ? 'bg-slate-900/70 border-sky-400/30 text-sky-200 hover:bg-sky-900/60'
                : 'bg-white/80 border-sky-300 text-sky-900 hover:bg-white'
            }`}
          >
            <Globe className="w-3.5 h-3.5 text-sky-500" />
            {lang === 'en' ? 'සිංහල' : 'English'}
          </button>

          <button
            type="button"
            onClick={() => setDarkMode(!darkMode)}
            aria-label="Toggle Theme"
            className={`p-2 rounded-xl border backdrop-blur-md transition ${
              darkMode
                ? 'bg-slate-900/70 border-sky-400/30 text-amber-300 hover:bg-sky-900/60'
                : 'bg-white/80 border-sky-300 text-sky-900 hover:bg-white'
            }`}
          >
            {darkMode ? <Sun className="w-4 h-4" /> : <Moon className="w-4 h-4" />}
          </button>
        </div>
      </div>

      <div
        className={`relative z-10 max-w-md w-full mx-auto my-6 rounded-3xl p-6 sm:p-7 border backdrop-blur-xl shadow-2xl transition-transform ${
          shake ? 'animate-bounce' : ''
        } ${
          darkMode
            ? 'bg-slate-900/75 border-sky-400/25 shadow-sky-950/60'
            : 'bg-white/80 border-sky-200 shadow-sky-300/40'
        }`}
      >
        <div className="text-center mb-5">
          <div className="relative inline-block mb-3">
            <img
              src={config.groupPhoto || DEFAULT_GROUP_PHOTO}
              alt="SAHODARAYO Group"
              onError={(e) => {
                e.currentTarget.src = FALLBACK_AVATAR_SVG;
              }}
              className="w-20 h-20 rounded-full object-cover mx-auto ring-4 ring-sky-400/60 shadow-lg"
            />
            <span className="absolute -bottom-1 -right-1 w-7 h-7 rounded-full bg-sky-500 text-white flex items-center justify-center shadow">
              <Lock className="w-3.5 h-3.5" />
            </span>
          </div>
          <h1 className="text-2xl font-black tracking-tight">{t.loginTitle}</h1>
          <p className="text-xs sm:text-sm opacity-75 mt-1">{t.loginSub}</p>
        </div>

        <div
          className={`grid grid-cols-3 gap-1 p-1 rounded-2xl mb-5 text-[11px] sm:text-xs font-bold ${
            darkMode ? 'bg-slate-950/70' : 'bg-sky-100/90'
          }`}
        >
          <button
            type="button"
            onClick={() => {
              setActiveTab('phone');
              setErrorMsg('');
              setInfoMsg('');
            }}
            className={`py-2 px-1.5 rounded-xl flex items-center justify-center gap-1 transition ${
              activeTab === 'phone'
                ? 'bg-sky-600 text-white shadow'
                : 'opacity-75 hover:opacity-100'
            }`}
          >
            <Phone className="w-3.5 h-3.5 shrink-0" />
            <span className="truncate">{t.tabPhone}</span>
          </button>

          <button
            type="button"
            onClick={() => {
              setActiveTab('group');
              setErrorMsg('');
              setInfoMsg('');
              clearRecaptcha();
            }}
            className={`py-2 px-1.5 rounded-xl flex items-center justify-center gap-1 transition ${
              activeTab === 'group'
                ? 'bg-sky-600 text-white shadow'
                : 'opacity-75 hover:opacity-100'
            }`}
          >
            <KeyRound className="w-3.5 h-3.5 shrink-0" />
            <span className="truncate">{t.tabGroup}</span>
          </button>

          <button
            type="button"
            onClick={() => {
              setActiveTab('dev');
              setErrorMsg('');
              setInfoMsg('');
              clearRecaptcha();
            }}
            className={`py-2 px-1.5 rounded-xl flex items-center justify-center gap-1 transition ${
              activeTab === 'dev'
                ? 'bg-gradient-to-r from-indigo-600 to-sky-600 text-white shadow'
                : 'opacity-75 hover:opacity-100'
            }`}
          >
            <Terminal className="w-3.5 h-3.5 shrink-0" />
            <span className="truncate">{t.tabDev}</span>
          </button>
        </div>

        {errorMsg && (
          <div className="mb-4 p-3 rounded-2xl bg-rose-500/15 border border-rose-500/40 text-rose-500 text-xs font-medium flex items-center gap-2">
            <AlertCircle className="w-4 h-4 shrink-0" />
            <span>{errorMsg}</span>
          </div>
        )}

        {infoMsg && (
          <div className="mb-4 p-3 rounded-2xl bg-sky-500/15 border border-sky-400/40 text-sky-600 dark:text-sky-300 text-xs font-medium flex items-center gap-2">
            <CheckCircle2 className="w-4 h-4 shrink-0" />
            <span>{infoMsg}</span>
          </div>
        )}

        {activeTab === 'phone' && (
          <form onSubmit={otpSent ? handleVerifyOtp : handleSendOtp} className="space-y-4">
            <div>
              <label className="block text-xs font-bold mb-1.5">{t.phoneLabel}</label>
              <div className="relative">
                <Smartphone className="w-4 h-4 text-sky-500 absolute left-3.5 top-1/2 -translate-y-1/2" />
                <input
                  type="tel"
                  disabled={otpSent || sendingOtp || verifyingOtp}
                  value={phoneInput}
                  onChange={(e) => setPhoneInput(e.target.value)}
                  placeholder={t.phonePlaceholder}
                  className={`w-full pl-10 pr-4 py-2.5 rounded-xl border text-sm outline-none focus:ring-2 focus:ring-sky-400 disabled:opacity-70 ${
                    darkMode
                      ? 'bg-slate-950/70 border-sky-400/25 text-white'
                      : 'bg-white border-sky-200 text-slate-900'
                  }`}
                />
              </div>
            </div>

            {matchedMember && otpSent && (
              <div
                className={`p-3 rounded-2xl border flex items-center justify-between gap-3 ${
                  darkMode ? 'bg-sky-950/50 border-sky-400/30' : 'bg-sky-50 border-sky-200'
                }`}
              >
                <div className="flex items-center gap-3 min-w-0">
                  <img
                    src={matchedMember.avatar || config.groupPhoto || FALLBACK_AVATAR_SVG}
                    alt={matchedMember.name}
                    onError={(e) => {
                      e.currentTarget.src = FALLBACK_AVATAR_SVG;
                    }}
                    className="w-10 h-10 rounded-full object-cover ring-2 ring-sky-400 shrink-0"
                  />
                  <div className="min-w-0">
                    <div className="text-sm font-bold truncate">{matchedMember.name}</div>
                    <div className="text-[11px] opacity-75 truncate">
                      {targetE164} • {matchedMember.role}
                    </div>
                  </div>
                </div>
                <button
                  type="button"
                  onClick={resetPhoneOtpFlow}
                  className="text-[11px] font-bold text-sky-600 dark:text-sky-300 hover:underline shrink-0"
                >
                  {t.resendOtp}
                </button>
              </div>
            )}

            {otpSent && (
              <div>
                <label className="block text-xs font-bold mb-1.5">{t.otpLabel}</label>
                <input
                  type="text"
                  inputMode="numeric"
                  autoComplete="one-time-code"
                  maxLength={6}
                  disabled={verifyingOtp}
                  value={otpInput}
                  onChange={(e) => setOtpInput(e.target.value.replace(/\D/g, ''))}
                  placeholder={t.otpPlaceholder}
                  className={`w-full px-4 py-2.5 rounded-xl border text-sm tracking-widest font-mono outline-none focus:ring-2 focus:ring-sky-400 ${
                    darkMode
                      ? 'bg-slate-950/70 border-sky-400/25 text-white'
                      : 'bg-white border-sky-200 text-slate-900'
                  }`}
                />
              </div>
            )}

            <div
              className={`flex justify-center overflow-x-auto ${otpSent ? 'hidden' : 'block'}`}
            >
              <div ref={recaptchaContainerRef} id="sahodarayo-recaptcha-container" />
            </div>

            <label className="flex items-center gap-2 text-xs cursor-pointer select-none">
              <input
                type="checkbox"
                checked={rememberDevice}
                onChange={(e) => setRememberDevice(e.target.checked)}
                className="rounded accent-sky-600 w-4 h-4"
              />
              <span>{t.rememberDevice}</span>
            </label>

            <button
              type="submit"
              disabled={sendingOtp || verifyingOtp}
              className="w-full py-3 rounded-xl bg-gradient-to-r from-sky-500 to-cyan-500 hover:from-sky-400 hover:to-cyan-400 disabled:opacity-60 text-slate-950 font-extrabold text-sm shadow-lg shadow-sky-500/25 flex items-center justify-center gap-2 transition"
            >
              <Unlock className="w-4 h-4" />
              <span>
                {otpSent
                  ? verifyingOtp
                    ? t.verifyingOtp
                    : t.verifyLogin
                  : sendingOtp
                    ? t.sendingOtp
                    : t.sendOtp}
              </span>
            </button>
          </form>
        )}

        {activeTab === 'group' && (
          <form onSubmit={handleGroupLogin} className="space-y-4">
            <div>
              <label className="block text-xs font-bold mb-1.5">{t.groupPassLabel}</label>
              <div className="relative">
                <input
                  type={showGroupPass ? 'text' : 'password'}
                  value={groupPassword}
                  onChange={(e) => setGroupPassword(e.target.value)}
                  placeholder={t.groupPassPlaceholder}
                  className={`w-full pl-4 pr-11 py-2.5 rounded-xl border text-sm outline-none focus:ring-2 focus:ring-sky-400 ${
                    darkMode
                      ? 'bg-slate-950/70 border-sky-400/25 text-white'
                      : 'bg-white border-sky-200 text-slate-900'
                  }`}
                />
                <button
                  type="button"
                  onClick={() => setShowGroupPass(!showGroupPass)}
                  aria-label="Toggle Password Visibility"
                  className="absolute right-3 top-1/2 -translate-y-1/2 opacity-70 hover:opacity-100"
                >
                  {showGroupPass ? <EyeOff className="w-4 h-4" /> : <Eye className="w-4 h-4" />}
                </button>
              </div>
            </div>

            <button
              type="submit"
              className="w-full py-3 rounded-xl bg-gradient-to-r from-sky-500 to-cyan-500 hover:from-sky-400 hover:to-cyan-400 text-slate-950 font-extrabold text-sm shadow-lg shadow-sky-500/25 flex items-center justify-center gap-2 transition"
            >
              <Sparkles className="w-4 h-4" />
              <span>{t.unlockGroup}</span>
            </button>
          </form>
        )}

        {activeTab === 'dev' && (
          <form onSubmit={handleDevLogin} className="space-y-4">
            <div
              className={`p-3 rounded-2xl border text-xs ${
                darkMode
                  ? 'bg-indigo-950/50 border-indigo-400/30 text-indigo-200'
                  : 'bg-sky-50 border-sky-200 text-sky-900'
              }`}
            >
              <div className="font-bold flex items-center gap-1.5 mb-0.5">
                <Crown className="w-3.5 h-3.5 text-amber-400" />
                <span>{t.devTitle}</span>
              </div>
              <p className="opacity-80">{t.devSub}</p>
            </div>

            <div>
              <label className="block text-xs font-bold mb-1.5">{t.devPassLabel}</label>
              <div className="relative">
                <input
                  type={showDevPass ? 'text' : 'password'}
                  value={devPassword}
                  onChange={(e) => setDevPassword(e.target.value)}
                  placeholder={t.devPassPlaceholder}
                  className={`w-full pl-4 pr-11 py-2.5 rounded-xl border text-sm outline-none focus:ring-2 focus:ring-indigo-400 ${
                    darkMode
                      ? 'bg-slate-950/70 border-indigo-400/30 text-white'
                      : 'bg-white border-sky-200 text-slate-900'
                  }`}
                />
                <button
                  type="button"
                  onClick={() => setShowDevPass(!showDevPass)}
                  aria-label="Toggle Developer Password Visibility"
                  className="absolute right-3 top-1/2 -translate-y-1/2 opacity-70 hover:opacity-100"
                >
                  {showDevPass ? <EyeOff className="w-4 h-4" /> : <Eye className="w-4 h-4" />}
                </button>
              </div>
            </div>

            <button
              type="submit"
              className="w-full py-3 rounded-xl bg-gradient-to-r from-indigo-600 to-sky-600 hover:from-indigo-500 hover:to-sky-500 text-white font-extrabold text-sm shadow-lg shadow-indigo-500/25 flex items-center justify-center gap-2 transition"
            >
              <Shield className="w-4 h-4" />
              <span>{t.enterDev}</span>
            </button>
          </form>
        )}
      </div>

      <div className="relative z-10 text-center text-xs opacity-75">
        {config.footerText} • {config.developerCredit}
      </div>
    </div>
  );
}

// ==========================================
// 6. MAIN PORTAL & ALL COMMUNITY SECTIONS
// ==========================================
function SahodarayoPortal({
  session,
  onLogout,
  config,
  setConfig,
  members,
  setMembers,
  memories,
  setMemories,
  wallPosts,
  setWallPosts,
  events,
  setEvents,
  polls,
  setPolls,
  guestbook,
  setGuestbook,
  announcements,
  setAnnouncements,
  trustedSessions,
  setTrustedSessions,
  activityLogs,
  onLogActivity,
  lang,
  setLang,
  darkMode,
  setDarkMode,
}) {
  const t = I18N[lang] || I18N.en;
  const isDeveloper = Boolean(session?.isDeveloper);
  const isMainAdmin = session?.tier === 'MAIN_ADMIN' || session?.name === 'Pamithu';
  const canAdmin = isDeveloper || isMainAdmin;

  const [tab, setTab] = useState('home');
  const [now, setNow] = useState(() => new Date());
  const [cursorPos, setCursorPos] = useState({ x: -100, y: -100 });

  const [memberSearch, setMemberSearch] = useState('');
  const [sortAsc, setSortAsc] = useState(true);
  const [selectedMember, setSelectedMember] = useState(null);

  const [lightboxMem, setLightboxMem] = useState(null);
  const [memTitle, setMemTitle] = useState('');
  const [memCaption, setMemCaption] = useState('');
  const [memImage, setMemImage] = useState('');
  const [copiedId, setCopiedId] = useState('');

  const [wallText, setWallText] = useState('');
  const [wallAuthor, setWallAuthor] = useState(session?.name || 'Pamithu');
  const [gbName, setGbName] = useState(session?.name || '');
  const [gbMsg, setGbMsg] = useState('');

  const [evTitle, setEvTitle] = useState('');
  const [evDate, setEvDate] = useState('');
  const [evDesc, setEvDesc] = useState('');
  const [pollQuestion, setPollQuestion] = useState('');
  const [pollOptionsText, setPollOptionsText] = useState('Option A, Option B, Option C');
  const [votedPolls, setVotedPolls] = useState(() => safeGetStorage('sahodaray_voted_polls', {}));

  const [pickedMember, setPickedMember] = useState(null);
  const [quoteIdx, setQuoteIdx] = useState(0);
  const [funnyIdx, setFunnyIdx] = useState(0);
  const [wyrIdx, setWyrIdx] = useState(0);
  const [challengeIdx, setChallengeIdx] = useState(0);

  const [devSubTab, setDevSubTab] = useState('overview');
  const [newMemberName, setNewMemberName] = useState('');
  const [newMemberRole, setNewMemberRole] = useState('Member');
  const [newMemberPhone, setNewMemberPhone] = useState('');
  const [confirmAction, setConfirmAction] = useState(null);
  const [devNotice, setDevNotice] = useState('');

  useEffect(() => {
    const timer = setInterval(() => setNow(new Date()), 1000);
    return () => clearInterval(timer);
  }, []);

  useEffect(() => {
    if (!hasWindow) return;
    const onMove = (e) => setCursorPos({ x: e.clientX, y: e.clientY });
    window.addEventListener('mousemove', onMove, { passive: true });
    return () => window.removeEventListener('mousemove', onMove);
  }, []);

  useEffect(() => {
    if (!hasDocument) return;
    document.title = config.siteTitle || 'SAHODARAYO';
    let link = document.querySelector("link[rel~='icon']");
    if (!link) {
      link = document.createElement('link');
      link.rel = 'icon';
      document.head.appendChild(link);
    }
    link.href = config.groupPhoto || DEFAULT_GROUP_PHOTO;
  }, [config.siteTitle, config.groupPhoto]);

  const onlineCount = useMemo(
    () => members.filter((m) => m.active !== false && m.status === 'online').length,
    [members]
  );

  const daysTogether = useMemo(() => {
    const start = new Date(config.anniversaryDate || '2022-01-15').getTime();
    if (Number.isNaN(start)) return 0;
    return Math.max(0, Math.floor((Date.now() - start) / (1000 * 60 * 60 * 24)));
  }, [config.anniversaryDate]);

  const filteredMembers = useMemo(() => {
    const q = memberSearch.trim().toLowerCase();
    const list = members.filter((m) => m.active !== false);
    const searched = q
      ? list.filter(
          (m) =>
            m.name.toLowerCase().includes(q) || m.role.toLowerCase().includes(q)
        )
      : list;
    return [...searched].sort((a, b) =>
      sortAsc ? a.name.localeCompare(b.name) : b.name.localeCompare(a.name)
    );
  }, [members, memberSearch, sortAsc]);

  const handleImageFile = (file, setter) => {
    if (!file) return;
    const reader = new FileReader();
    reader.onload = () => {
      if (typeof reader.result === 'string') setter(reader.result);
    };
    reader.readAsDataURL(file);
  };

  const handleAddMemory = (e) => {
    e.preventDefault();
    if (!memTitle.trim()) return;
    const item = {
      id: 'mem-' + Date.now(),
      title: memTitle.trim(),
      date: new Date().toISOString().slice(0, 10),
      caption: memCaption.trim() || config.tagline,
      image: memImage || config.groupPhoto || DEFAULT_GROUP_PHOTO,
      uploadedBy: session?.name || 'Member',
      special: false,
    };
    setMemories([item, ...memories]);
    setMemTitle('');
    setMemCaption('');
    setMemImage('');
    onLogActivity(`Uploaded memory: ${item.title}`);
  };

  const handleShareMemoryLink = (mem) => {
    const shareText = `${config.groupName} — ${mem.title} (${mem.date}): ${mem.caption}`;
    if (hasWindow && navigator.clipboard?.writeText) {
      navigator.clipboard.writeText(shareText).catch(() => {});
    }
    setCopiedId(mem.id);
    setTimeout(() => setCopiedId(''), 1800);
  };

  const handlePostWall = (e) => {
    e.preventDefault();
    if (!wallText.trim()) return;
    const post = {
      id: 'w-' + Date.now(),
      author: wallAuthor.trim() || session?.name || 'Member',
      message: wallText.trim(),
      timestamp: new Date().toLocaleString(),
      reactions: { heart: 1, laugh: 0, fire: 0 },
    };
    setWallPosts([post, ...wallPosts]);
    setWallText('');
    onLogActivity(`Posted on Friendship Wall: ${post.author}`);
  };

  const handleReact = (postId, key) => {
    setWallPosts(
      wallPosts.map((p) =>
        p.id === postId
          ? { ...p, reactions: { ...p.reactions, [key]: (p.reactions?.[key] || 0) + 1 } }
          : p
      )
    );
  };

  const handleAddGuestbook = (e) => {
    e.preventDefault();
    if (!gbMsg.trim()) return;
    const entry = {
      id: 'gb-' + Date.now(),
      name: gbName.trim() || session?.name || 'Friend',
      message: gbMsg.trim(),
      time: new Date().toLocaleString(),
    };
    setGuestbook([entry, ...guestbook]);
    setGbMsg('');
    onLogActivity(`Signed Guestbook: ${entry.name}`);
  };

  const handleCreateEvent = (e) => {
    e.preventDefault();
    if (!evTitle.trim() || !evDate) return;
    const newEv = {
      id: 'ev-' + Date.now(),
      title: evTitle.trim(),
      date: evDate,
      description: evDesc.trim() || 'SAHODARAYO brotherhood gathering.',
      image: '',
      createdBy: session?.name || 'Member',
    };
    setEvents([newEv, ...events]);
    setEvTitle('');
    setEvDate('');
    setEvDesc('');
    onLogActivity(`Created event: ${newEv.title}`);
  };

  const handleCreatePoll = (e) => {
    e.preventDefault();
    if (!pollQuestion.trim()) return;
    const opts = pollOptionsText
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean)
      .map((label, idx) => ({ id: `o-${Date.now()}-${idx}`, label, votes: 0 }));
    if (opts.length < 2) return;
    const created = {
      id: 'poll-' + Date.now(),
      question: pollQuestion.trim(),
      options: opts,
      active: true,
    };
    setPolls([created, ...polls]);
    setPollQuestion('');
    onLogActivity(`Created poll: ${created.question}`);
  };

  const handleVote = (pollId, optionId) => {
    if (votedPolls[pollId]) return;
    setPolls(
      polls.map((pl) =>
        pl.id === pollId
          ? {
              ...pl,
              options: pl.options.map((o) =>
                o.id === optionId ? { ...o, votes: o.votes + 1 } : o
              ),
            }
          : pl
      )
    );
    const nextVoted = { ...votedPolls, [pollId]: optionId };
    setVotedPolls(nextVoted);
    safeSetStorage('sahodaray_voted_polls', nextVoted);
    onLogActivity('Cast a vote in Polls');
  };

  const getCountdown = (targetStr) => {
    const diff = new Date(targetStr).getTime() - now.getTime();
    if (Number.isNaN(diff) || diff <= 0) return lang === 'si' ? 'ආරම්භ වී ඇත' : 'Happening / Passed';
    const d = Math.floor(diff / 86400000);
    const h = Math.floor((diff % 86400000) / 3600000);
    const m = Math.floor((diff % 3600000) / 60000);
    const s = Math.floor((diff % 60000) / 1000);
    return `${d}d ${h}h ${m}m ${s}s`;
  };

  const triggerConfirm = (title, desc, actionFn) => {
    setConfirmAction({ title, desc, actionFn });
  };

  const executeConfirmedAction = () => {
    if (confirmAction?.actionFn) confirmAction.actionFn();
    setConfirmAction(null);
  };

  const handleDevAddMember = (e) => {
    e.preventDefault();
    if (!newMemberName.trim()) return;
    const item = {
      id: 'm-' + Date.now(),
      name: newMemberName.trim(),
      role: newMemberRole.trim() || 'Member',
      tier: 'MEMBER',
      phone: normalizeLocalPhone(newMemberPhone),
      bio: 'SAHODARAYO member.',
      avatar: '',
      status: 'online',
      active: true,
      joined: new Date().toISOString().slice(0, 10),
    };
    setMembers([...members, item]);
    setNewMemberName('');
    setNewMemberRole('Member');
    setNewMemberPhone('');
    setDevNotice(`Added member: ${item.name}`);
    onLogActivity(`Developer added member: ${item.name}`);
  };

  const navItems = [
    { id: 'home', label: t.home, icon: Sparkles },
    { id: 'members', label: t.members, icon: Users },
    { id: 'memories', label: t.memories, icon: Camera },
    { id: 'wall', label: t.wall, icon: MessageSquareHeart },
    { id: 'events', label: t.events, icon: Calendar },
    { id: 'polls', label: t.polls, icon: BarChart3 },
    { id: 'fun', label: t.fun, icon: Gamepad2 },
    { id: 'settings', label: t.settings, icon: Settings },
    ...(isDeveloper ? [{ id: 'devpanel', label: t.devPanel, icon: Terminal }] : []),
  ];

  const cardClass = `rounded-3xl border backdrop-blur-xl transition ${
    darkMode
      ? 'bg-slate-900/75 border-sky-400/20 text-sky-50'
      : 'bg-white/85 border-sky-200/80 text-slate-900 shadow-sm'
  }`;

  const inputClass = `w-full px-3.5 py-2.5 rounded-xl border text-sm outline-none focus:ring-2 focus:ring-sky-400 ${
    darkMode
      ? 'bg-slate-950/70 border-sky-400/25 text-white'
      : 'bg-white border-sky-200 text-slate-900'
  }`;

  return (
    <div
      className={`min-h-screen pb-24 lg:pb-12 transition-colors ${
        darkMode
          ? 'bg-gradient-to-br from-slate-950 via-sky-950 to-slate-900 text-sky-50'
          : 'bg-gradient-to-br from-sky-100 via-cyan-50 to-sky-200 text-slate-900'
      }`}
    >
      <div
        className="pointer-events-none hidden lg:block fixed w-64 h-64 rounded-full bg-sky-400/15 blur-3xl -translate-x-1/2 -translate-y-1/2 z-0 transition-transform duration-75"
        style={{ left: cursorPos.x, top: cursorPos.y }}
      />

      <header
        className={`sticky top-0 z-30 border-b backdrop-blur-xl ${
          darkMode
            ? 'bg-slate-950/80 border-sky-400/20'
            : 'bg-white/80 border-sky-200'
        }`}
      >
        <div className="max-w-7xl mx-auto px-4 h-16 flex items-center justify-between gap-3">
          <button
            type="button"
            onClick={() => setTab('home')}
            className="flex items-center gap-2.5 text-left"
          >
            <img
              src={config.groupPhoto || DEFAULT_GROUP_PHOTO}
              alt={config.groupName}
              onError={(e) => {
                e.currentTarget.src = FALLBACK_AVATAR_SVG;
              }}
              className="w-10 h-10 rounded-full object-cover ring-2 ring-sky-400"
            />
            <div>
              <span className="font-black tracking-wide text-sm sm:text-base block leading-none">
                {config.groupName}
              </span>
              <span className="text-[11px] text-sky-600 dark:text-sky-300 font-medium">
                {session?.name} • {session?.role}
              </span>
            </div>
          </button>

          <nav className="hidden lg:flex items-center gap-1">
            {navItems.map((item) => {
              const Icon = item.icon;
              const active = tab === item.id;
              return (
                <button
                  key={item.id}
                  type="button"
                  onClick={() => setTab(item.id)}
                  className={`px-3 py-1.5 rounded-xl text-xs font-bold flex items-center gap-1.5 transition ${
                    active
                      ? 'bg-sky-500 text-slate-950 shadow'
                      : 'hover:bg-sky-500/15'
                  }`}
                >
                  <Icon className="w-3.5 h-3.5" />
                  <span>{item.label}</span>
                </button>
              );
            })}
          </nav>

          <div className="flex items-center gap-2">
            <button
              type="button"
              onClick={() => setLang(lang === 'en' ? 'si' : 'en')}
              className="px-2.5 py-1.5 rounded-xl text-xs font-bold bg-sky-500/15 hover:bg-sky-500/25 border border-sky-400/30 flex items-center gap-1"
            >
              <Globe className="w-3.5 h-3.5 text-sky-500" />
              <span>{lang === 'en' ? 'සිංහල' : 'EN'}</span>
            </button>

            <button
              type="button"
              onClick={() => setDarkMode(!darkMode)}
              aria-label="Toggle Theme"
              className="p-2 rounded-xl bg-sky-500/15 hover:bg-sky-500/25 border border-sky-400/30"
            >
              {darkMode ? (
                <Sun className="w-4 h-4 text-amber-300" />
              ) : (
                <Moon className="w-4 h-4 text-sky-800" />
              )}
            </button>

            <button
              type="button"
              onClick={onLogout}
              className="px-3 py-1.5 rounded-xl text-xs font-bold bg-rose-500/15 hover:bg-rose-500/25 text-rose-500 border border-rose-500/30 flex items-center gap-1"
            >
              <LogOut className="w-3.5 h-3.5" />
              <span className="hidden sm:inline">{t.logout}</span>
            </button>
          </div>
        </div>
      </header>

      <main className="relative z-10 max-w-7xl mx-auto px-4 pt-6 space-y-6">
        {config.maintenanceMode && !isDeveloper && (
          <div className="p-4 rounded-2xl bg-amber-500/15 border border-amber-500/40 text-amber-600 dark:text-amber-300 text-sm font-semibold flex items-center gap-2">
            <ShieldAlert className="w-5 h-5 shrink-0" />
            <span>
              Maintenance Mode is active — Sasmitha is performing system updates.
            </span>
          </div>
        )}

        {tab === 'home' && (
          <div className="space-y-6">
            <section className={`${cardClass} p-6 sm:p-8 overflow-hidden relative`}>
              <div className="flex flex-col md:flex-row items-center gap-6">
                <img
                  src={config.groupPhoto || DEFAULT_GROUP_PHOTO}
                  alt={config.groupName}
                  onError={(e) => {
                    e.currentTarget.src = FALLBACK_AVATAR_SVG;
                  }}
                  className="w-32 h-32 sm:w-40 sm:h-40 rounded-3xl object-cover ring-4 ring-sky-400/60 shadow-xl shrink-0"
                />
                <div className="flex-1 text-center md:text-left space-y-2">
                  <div className="inline-flex items-center gap-2 px-3 py-1 rounded-full bg-sky-500/15 border border-sky-400/30 text-xs font-bold text-sky-600 dark:text-sky-300">
                    <Sparkles className="w-3.5 h-3.5" />
                    <span>{config.welcomeMessage}</span>
                  </div>
                  <h1 className="text-3xl sm:text-5xl font-black tracking-tight">
                    {config.groupName}
                  </h1>
                  <p className="text-base sm:text-lg font-semibold text-sky-600 dark:text-sky-300">
                    {config.tagline}
                  </p>
                  <p className="text-xs sm:text-sm opacity-80 max-w-2xl">
                    {config.description}
                  </p>
                </div>

                <div className="w-full md:w-auto p-4 rounded-2xl bg-sky-500/10 border border-sky-400/25 text-center md:text-right shrink-0">
                  <div className="text-xs uppercase tracking-wider opacity-70 font-bold">
                    {now.toLocaleDateString(lang === 'si' ? 'si-LK' : 'en-US', {
                      weekday: 'short',
                      month: 'short',
                      day: 'numeric',
                      year: 'numeric',
                    })}
                  </div>
                  <div className="text-2xl sm:text-3xl font-black font-mono text-sky-600 dark:text-sky-300 mt-0.5">
                    {now.toLocaleTimeString()}
                  </div>
                </div>
              </div>
            </section>

            <div className="grid grid-cols-2 lg:grid-cols-4 gap-4">
              {[
                { label: t.totalMembers, value: filteredMembers.length, icon: Users },
                { label: t.onlineNow, value: onlineCount, icon: UserCheck },
                { label: t.memoriesCount, value: memories.length, icon: Camera },
                { label: t.daysTogether, value: daysTogether, icon: Heart },
              ].map((stat, idx) => {
                const SIcon = stat.icon;
                return (
                  <div key={idx} className={`${cardClass} p-4 flex items-center gap-3.5`}>
                    <div className="w-11 h-11 rounded-2xl bg-sky-500/15 flex items-center justify-center text-sky-500 shrink-0">
                      <SIcon className="w-5 h-5" />
                    </div>
                    <div>
                      <div className="text-2xl font-black">{stat.value}</div>
                      <div className="text-xs opacity-75 font-medium">{stat.label}</div>
                    </div>
                  </div>
                );
              })}
            </div>

            <div className="grid grid-cols-1 lg:grid-cols-2 gap-6">
              <div className={`${cardClass} p-6 flex flex-col justify-between`}>
                <div>
                  <div className="text-xs font-bold uppercase tracking-wider text-sky-500 mb-2">
                    {lang === 'si' ? 'සහෝදරත්ව උපුටනය' : 'Brotherhood Quote'}
                  </div>
                  <p className="text-lg sm:text-xl font-bold leading-relaxed">
                    “{lang === 'si' ? QUOTES[quoteIdx].si : QUOTES[quoteIdx].en}”
                  </p>
                </div>
                <button
                  type="button"
                  onClick={() => setQuoteIdx((quoteIdx + 1) % QUOTES.length)}
                  className="mt-4 self-start px-4 py-2 rounded-xl bg-sky-500/15 hover:bg-sky-500/25 text-xs font-bold flex items-center gap-1.5"
                >
                  <RefreshCw className="w-3.5 h-3.5" />
                  <span>{lang === 'si' ? 'තවත් උපුටනයක්' : 'Next Quote'}</span>
                </button>
              </div>

              <div className={`${cardClass} p-6 space-y-3`}>
                <div className="text-xs font-bold uppercase tracking-wider text-sky-500 flex items-center gap-1.5">
                  <Bell className="w-3.5 h-3.5" />
                  <span>{lang === 'si' ? 'නිවේදන' : 'Group Announcements'}</span>
                </div>
                {announcements.map((ann) => (
                  <div
                    key={ann.id}
                    className="p-3.5 rounded-2xl bg-sky-500/10 border border-sky-400/20"
                  >
                    <div className="font-bold text-sm">{ann.title}</div>
                    <p className="text-xs opacity-80 mt-1">{ann.body}</p>
                    <div className="text-[11px] opacity-60 mt-1.5">
                      {ann.author} • {ann.date}
                    </div>
                  </div>
                ))}
              </div>
            </div>
          </div>
        )}

        {tab === 'members' && (
          <div className="space-y-5">
            <div className={`${cardClass} p-5 flex flex-col sm:flex-row gap-3 justify-between`}>
              <div className="relative flex-1">
                <Search className="w-4 h-4 text-sky-500 absolute left-3.5 top-1/2 -translate-y-1/2" />
                <input
                  type="text"
                  value={memberSearch}
                  onChange={(e) => setMemberSearch(e.target.value)}
                  placeholder={lang === 'si' ? 'සාමාජිකයින් සොයන්න...' : 'Search members by name or role...'}
                  className={`${inputClass} pl-10`}
                />
              </div>
              <button
                type="button"
                onClick={() => setSortAsc(!sortAsc)}
                className="px-4 py-2.5 rounded-xl bg-sky-500/15 hover:bg-sky-500/25 border border-sky-400/30 text-xs font-bold flex items-center justify-center gap-1.5"
              >
                <ArrowUpDown className="w-3.5 h-3.5" />
                <span>{sortAsc ? 'A → Z' : 'Z → A'}</span>
              </button>
            </div>

            <div className="grid grid-cols-1 sm:grid-cols-2 lg:grid-cols-3 gap-4">
              {filteredMembers.map((m) => (
                <button
                  key={m.id}
                  type="button"
                  onClick={() => setSelectedMember(m)}
                  className={`${cardClass} p-5 text-left hover:scale-[1.01] flex items-center gap-4`}
                >
                  <div className="relative shrink-0">
                    <img
                      src={m.avatar || config.groupPhoto || FALLBACK_AVATAR_SVG}
                      alt={m.name}
                      onError={(e) => {
                        e.currentTarget.src = FALLBACK_AVATAR_SVG;
                      }}
                      className="w-14 h-14 rounded-2xl object-cover ring-2 ring-sky-400/60"
                    />
                    <span
                      className={`absolute -bottom-1 -right-1 w-3.5 h-3.5 rounded-full border-2 border-white ${
                        m.status === 'online' ? 'bg-emerald-400' : 'bg-amber-400'
                      }`}
                    />
                  </div>
                  <div className="min-w-0 flex-1">
                    <div className="font-extrabold text-base truncate">{m.name}</div>
                    <div className="text-xs opacity-75 truncate">{m.role}</div>
                    <div className="mt-1.5 flex flex-wrap gap-1.5">
                      {m.tier === 'SUPER_ADMIN' && (
                        <span className="px-2 py-0.5 rounded-full text-[10px] font-black bg-indigo-500/20 text-indigo-400 border border-indigo-400/30">
                          SUPER ADMIN
                        </span>
                      )}
                      {m.tier === 'MAIN_ADMIN' && (
                        <span className="px-2 py-0.5 rounded-full text-[10px] font-black bg-amber-500/20 text-amber-500 border border-amber-400/30">
                          MAIN ADMIN
                        </span>
                      )}
                    </div>
                  </div>
                  <ChevronRight className="w-4 h-4 opacity-50 shrink-0" />
                </button>
              ))}
            </div>

            {selectedMember && (
              <div className="fixed inset-0 z-50 bg-slate-950/70 backdrop-blur-sm flex items-center justify-center p-4">
                <div className={`${cardClass} max-w-md w-full p-6 relative space-y-4`}>
                  <button
                    type="button"
                    onClick={() => setSelectedMember(null)}
                    className="absolute top-4 right-4 p-1.5 rounded-xl bg-sky-500/15"
                  >
                    <X className="w-4 h-4" />
                  </button>
                  <div className="flex items-center gap-4">
                    <img
                      src={selectedMember.avatar || config.groupPhoto || FALLBACK_AVATAR_SVG}
                      alt={selectedMember.name}
                      onError={(e) => {
                        e.currentTarget.src = FALLBACK_AVATAR_SVG;
                      }}
                      className="w-16 h-16 rounded-2xl object-cover ring-2 ring-sky-400"
                    />
                    <div>
                      <h3 className="text-xl font-black">{selectedMember.name}</h3>
                      <p className="text-xs opacity-75">{selectedMember.role}</p>
                    </div>
                  </div>
                  <p className="text-sm opacity-85">{selectedMember.bio}</p>
                  <div className="text-xs opacity-70">
                    Joined: {selectedMember.joined} • Status: {selectedMember.status}
                  </div>
                </div>
              </div>
            )}
          </div>
        )}

        {tab === 'memories' && (
          <div className="space-y-6">
            <form onSubmit={handleAddMemory} className={`${cardClass} p-5 space-y-4`}>
              <h2 className="text-lg font-extrabold flex items-center gap-2">
                <Camera className="w-5 h-5 text-sky-500" />
                <span>{lang === 'si' ? 'නව මතකයක් එක් කරන්න' : 'Add a New Memory'}</span>
              </h2>
              <div className="grid grid-cols-1 sm:grid-cols-2 gap-3">
                <input
                  type="text"
                  value={memTitle}
                  onChange={(e) => setMemTitle(e.target.value)}
                  placeholder={lang === 'si' ? 'මතකයේ මාතෘකාව' : 'Memory title'}
                  className={inputClass}
                />
                <input
                  type="file"
                  accept="image/*"
                  onChange={(e) => handleImageFile(e.target.files?.[0], setMemImage)}
                  className={inputClass}
                />
              </div>
              <input
                type="text"
                value={memCaption}
                onChange={(e) => setMemCaption(e.target.value)}
                placeholder={lang === 'si' ? 'විස්තරය / Caption' : 'Caption or story behind this photo'}
                className={inputClass}
              />
              <button
                type="submit"
                className="px-5 py-2.5 rounded-xl bg-sky-500 hover:bg-sky-400 text-slate-950 font-extrabold text-xs sm:text-sm flex items-center gap-2"
              >
                <Plus className="w-4 h-4" />
                <span>{lang === 'si' ? 'මතකය සුරකින්න' : 'Save Memory'}</span>
              </button>
            </form>

            <div className="grid grid-cols-1 sm:grid-cols-2 lg:grid-cols-3 gap-5">
              {memories.map((mem) => (
                <div key={mem.id} className={`${cardClass} overflow-hidden flex flex-col`}>
                  <button
                    type="button"
                    onClick={() => setLightboxMem(mem)}
                    className="aspect-video w-full overflow-hidden text-left"
                  >
                    <img
                      src={mem.image || config.groupPhoto || DEFAULT_GROUP_PHOTO}
                      alt={mem.title}
                      onError={(e) => {
                        e.currentTarget.src = FALLBACK_AVATAR_SVG;
                      }}
                      className="w-full h-full object-cover hover:scale-105 transition-transform duration-300"
                    />
                  </button>
                  <div className="p-4 flex-1 flex flex-col justify-between space-y-3">
                    <div>
                      <div className="font-extrabold text-base">{mem.title}</div>
                      <p className="text-xs opacity-80 mt-1">{mem.caption}</p>
                    </div>
                    <div className="flex items-center justify-between text-xs opacity-70 pt-2 border-t border-sky-400/15">
                      <span>
                        {mem.uploadedBy} • {mem.date}
                      </span>
                      <div className="flex items-center gap-2">
                        <button
                          type="button"
                          onClick={() => handleShareMemoryLink(mem)}
                          className="p-1.5 rounded-lg bg-sky-500/15 hover:bg-sky-500/25"
                          title="Copy Memory Share Text"
                        >
                          {copiedId === mem.id ? (
                            <Check className="w-3.5 h-3.5 text-emerald-500" />
                          ) : (
                            <Share2 className="w-3.5 h-3.5" />
                          )}
                        </button>
                        {canAdmin && (
                          <button
                            type="button"
                            onClick={() =>
                              setMemories(memories.filter((item) => item.id !== mem.id))
                            }
                            className="p-1.5 rounded-lg bg-rose-500/15 text-rose-500"
                            title="Delete Memory"
                          >
                            <Trash2 className="w-3.5 h-3.5" />
                          </button>
                        )}
                      </div>
                    </div>
                  </div>
                </div>
              ))}
            </div>

            {lightboxMem && (
              <div
                onClick={() => setLightboxMem(null)}
                className="fixed inset-0 z-50 bg-slate-950/85 backdrop-blur-md flex items-center justify-center p-4"
              >
                <div
                  onClick={(e) => e.stopPropagation()}
                  className={`${cardClass} max-w-2xl w-full overflow-hidden`}
                >
                  <img
                    src={lightboxMem.image || config.groupPhoto || DEFAULT_GROUP_PHOTO}
                    alt={lightboxMem.title}
                    className="w-full max-h-[70vh] object-contain bg-slate-950"
                  />
                  <div className="p-4 flex items-center justify-between">
                    <div>
                      <div className="font-extrabold">{lightboxMem.title}</div>
                      <div className="text-xs opacity-75">{lightboxMem.caption}</div>
                    </div>
                    <button
                      type="button"
                      onClick={() => setLightboxMem(null)}
                      className="px-3 py-1.5 rounded-xl bg-sky-500 text-slate-950 text-xs font-bold"
                    >
                      Close
                    </button>
                  </div>
                </div>
              </div>
            )}
          </div>
        )}

        {tab === 'wall' && (
          <div className="grid grid-cols-1 lg:grid-cols-3 gap-6">
            <div className="lg:col-span-2 space-y-5">
              <form onSubmit={handlePostWall} className={`${cardClass} p-5 space-y-3`}>
                <h2 className="text-lg font-extrabold">{t.wall}</h2>
                <input
                  type="text"
                  value={wallAuthor}
                  onChange={(e) => setWallAuthor(e.target.value)}
                  placeholder="Your name"
                  className={inputClass}
                />
                <textarea
                  rows={2}
                  value={wallText}
                  onChange={(e) => setWallText(e.target.value)}
                  placeholder="Leave a brotherhood note or message..."
                  className={inputClass}
                />
                <button
                  type="submit"
                  className="px-5 py-2.5 rounded-xl bg-sky-500 hover:bg-sky-400 text-slate-950 font-extrabold text-xs sm:text-sm"
                >
                  Post Note
                </button>
              </form>

              {wallPosts.map((p) => (
                <div key={p.id} className={`${cardClass} p-5 space-y-3`}>
                  <div className="flex items-center justify-between">
                    <span className="font-extrabold text-sm">{p.author}</span>
                    <span className="text-xs opacity-60">{p.timestamp}</span>
                  </div>
                  <p className="text-sm leading-relaxed">{p.message}</p>
                  <div className="flex items-center justify-between pt-2 border-t border-sky-400/15">
                    <div className="flex items-center gap-2 text-xs">
                      <button
                        type="button"
                        onClick={() => handleReact(p.id, 'heart')}
                        className="px-2.5 py-1 rounded-full bg-rose-500/15 text-rose-500 font-bold flex items-center gap-1"
                      >
                        <Heart className="w-3.5 h-3.5" /> {p.reactions?.heart || 0}
                      </button>
                      <button
                        type="button"
                        onClick={() => handleReact(p.id, 'laugh')}
                        className="px-2.5 py-1 rounded-full bg-amber-500/15 text-amber-500 font-bold flex items-center gap-1"
                      >
                        <Laugh className="w-3.5 h-3.5" /> {p.reactions?.laugh || 0}
                      </button>
                      <button
                        type="button"
                        onClick={() => handleReact(p.id, 'fire')}
                        className="px-2.5 py-1 rounded-full bg-sky-500/15 text-sky-500 font-bold flex items-center gap-1"
                      >
                        <Flame className="w-3.5 h-3.5" /> {p.reactions?.fire || 0}
                      </button>
                    </div>
                    {canAdmin && (
                      <button
                        type="button"
                        onClick={() => setWallPosts(wallPosts.filter((x) => x.id !== p.id))}
                        className="text-xs text-rose-500 hover:underline"
                      >
                        Delete
                      </button>
                    )}
                  </div>
                </div>
              ))}
            </div>

            <div className={`${cardClass} p-5 space-y-4 h-fit`}>
              <h3 className="font-extrabold text-base flex items-center gap-2">
                <BookOpen className="w-4 h-4 text-sky-500" />
                <span>Digital Guestbook</span>
              </h3>
              <form onSubmit={handleAddGuestbook} className="space-y-2.5">
                <input
                  type="text"
                  value={gbName}
                  onChange={(e) => setGbName(e.target.value)}
                  placeholder="Name"
                  className={inputClass}
                />
                <input
                  type="text"
                  value={gbMsg}
                  onChange={(e) => setGbMsg(e.target.value)}
                  placeholder="Sign the guestbook..."
                  className={inputClass}
                />
                <button
                  type="submit"
                  className="w-full py-2 rounded-xl bg-sky-500 text-slate-950 font-bold text-xs"
                >
                  Sign Guestbook
                </button>
              </form>

              <div className="space-y-2.5 max-h-96 overflow-y-auto">
                {guestbook.map((g) => (
                  <div
                    key={g.id}
                    className="p-3 rounded-2xl bg-sky-500/10 border border-sky-400/20 text-xs"
                  >
                    <div className="font-bold">{g.name}</div>
                    <p className="mt-1 opacity-85">{g.message}</p>
                    <div className="text-[10px] opacity-60 mt-1">{g.time}</div>
                  </div>
                ))}
              </div>
            </div>
          </div>
        )}

        {tab === 'events' && (
          <div className="space-y-6">
            <form onSubmit={handleCreateEvent} className={`${cardClass} p-5 space-y-3`}>
              <h2 className="text-lg font-extrabold">{t.events}</h2>
              <div className="grid grid-cols-1 sm:grid-cols-2 gap-3">
                <input
                  type="text"
                  value={evTitle}
                  onChange={(e) => setEvTitle(e.target.value)}
                  placeholder="Event title"
                  className={inputClass}
                />
                <input
                  type="datetime-local"
                  value={evDate}
                  onChange={(e) => setEvDate(e.target.value)}
                  className={inputClass}
                />
              </div>
              <input
                type="text"
                value={evDesc}
                onChange={(e) => setEvDesc(e.target.value)}
                placeholder="Event description"
                className={inputClass}
              />
              <button
                type="submit"
                className="px-5 py-2.5 rounded-xl bg-sky-500 text-slate-950 font-extrabold text-xs sm:text-sm"
              >
                Create Event
              </button>
            </form>

            <div className="grid grid-cols-1 md:grid-cols-2 gap-4">
              {events.map((ev) => (
                <div key={ev.id} className={`${cardClass} p-5 space-y-3`}>
                  <div className="flex items-center justify-between gap-2">
                    <h3 className="font-extrabold text-base">{ev.title}</h3>
                    <span className="px-3 py-1 rounded-full bg-sky-500/15 text-sky-600 dark:text-sky-300 font-mono text-xs font-bold">
                      {getCountdown(ev.date)}
                    </span>
                  </div>
                  <p className="text-xs opacity-80">{ev.description}</p>
                  <div className="text-xs opacity-65 flex items-center justify-between">
                    <span>
                      {ev.date.replace('T', ' ')} • By {ev.createdBy}
                    </span>
                    {canAdmin && (
                      <button
                        type="button"
                        onClick={() => setEvents(events.filter((item) => item.id !== ev.id))}
                        className="text-rose-500 hover:underline"
                      >
                        Delete
                      </button>
                    )}
                  </div>
                </div>
              ))}
            </div>
          </div>
        )}

        {tab === 'polls' && (
          <div className="space-y-6">
            <form onSubmit={handleCreatePoll} className={`${cardClass} p-5 space-y-3`}>
              <h2 className="text-lg font-extrabold">{t.polls}</h2>
              <input
                type="text"
                value={pollQuestion}
                onChange={(e) => setPollQuestion(e.target.value)}
                placeholder="Ask a group poll question..."
                className={inputClass}
              />
              <input
                type="text"
                value={pollOptionsText}
                onChange={(e) => setPollOptionsText(e.target.value)}
                placeholder="Comma-separated options"
                className={inputClass}
              />
              <button
                type="submit"
                className="px-5 py-2.5 rounded-xl bg-sky-500 text-slate-950 font-extrabold text-xs sm:text-sm"
              >
                Create Poll
              </button>
            </form>

            <div className="grid grid-cols-1 md:grid-cols-2 gap-4">
              {polls.map((pl) => {
                const totalVotes = pl.options.reduce((acc, o) => acc + (o.votes || 0), 0);
                const hasVoted = Boolean(votedPolls[pl.id]);
                return (
                  <div key={pl.id} className={`${cardClass} p-5 space-y-3`}>
                    <div className="font-extrabold text-base">{pl.question}</div>
                    <div className="space-y-2">
                      {pl.options.map((opt) => {
                        const pct = totalVotes > 0 ? Math.round(((opt.votes || 0) / totalVotes) * 100) : 0;
                        return (
                          <button
                            key={opt.id}
                            type="button"
                            disabled={hasVoted}
                            onClick={() => handleVote(pl.id, opt.id)}
                            className="w-full text-left p-3 rounded-xl bg-sky-500/10 hover:bg-sky-500/20 border border-sky-400/20 transition disabled:cursor-default"
                          >
                            <div className="flex justify-between text-xs font-bold mb-1">
                              <span>{opt.label}</span>
                              <span>
                                {opt.votes || 0} ({pct}%)
                              </span>
                            </div>
                            <div className="h-2 rounded-full bg-sky-950/20 overflow-hidden">
                              <div
                                className="h-full bg-sky-500 transition-all"
                                style={{ width: `${pct}%` }}
                              />
                            </div>
                          </button>
                        );
                      })}
                    </div>
                    <div className="text-xs opacity-65">
                      Total votes: {totalVotes} {hasVoted ? '• You voted' : ''}
                    </div>
                  </div>
                );
              })}
            </div>
          </div>
        )}

        {tab === 'fun' && (
          <div className="grid grid-cols-1 md:grid-cols-2 gap-5">
            <div className={`${cardClass} p-5 space-y-3`}>
              <h3 className="font-extrabold text-base">Random Member Selector</h3>
              <p className="text-sm font-bold text-sky-600 dark:text-sky-300">
                {pickedMember ? pickedMember.name : 'Tap to pick a brother'}
              </p>
              <button
                type="button"
                onClick={() => {
                  const pool = filteredMembers.length ? filteredMembers : members;
                  setPickedMember(pool[Math.floor(Math.random() * pool.length)]);
                }}
                className="px-4 py-2 rounded-xl bg-sky-500 text-slate-950 font-bold text-xs"
              >
                Pick Random Member
              </button>
            </div>

            <div className={`${cardClass} p-5 space-y-3`}>
              <h3 className="font-extrabold text-base">Funny Group Question</h3>
              <p className="text-sm">
                {lang === 'si' ? FUNNY_QUESTIONS[funnyIdx].si : FUNNY_QUESTIONS[funnyIdx].en}
              </p>
              <button
                type="button"
                onClick={() => setFunnyIdx((funnyIdx + 1) % FUNNY_QUESTIONS.length)}
                className="px-4 py-2 rounded-xl bg-sky-500 text-slate-950 font-bold text-xs"
              >
                Next Question
              </button>
            </div>

            <div className={`${cardClass} p-5 space-y-3`}>
              <h3 className="font-extrabold text-base">Would You Rather</h3>
              <p className="text-sm">
                {lang === 'si' ? WOULD_YOU_RATHER[wyrIdx].si : WOULD_YOU_RATHER[wyrIdx].en}
              </p>
              <button
                type="button"
                onClick={() => setWyrIdx((wyrIdx + 1) % WOULD_YOU_RATHER.length)}
                className="px-4 py-2 rounded-xl bg-sky-500 text-slate-950 font-bold text-xs"
              >
                Next Prompt
              </button>
            </div>

            <div className={`${cardClass} p-5 space-y-3`}>
              <h3 className="font-extrabold text-base">Safe Brotherhood Challenge</h3>
              <p className="text-sm">
                {lang === 'si' ? CHALLENGES[challengeIdx].si : CHALLENGES[challengeIdx].en}
              </p>
              <button
                type="button"
                onClick={() => setChallengeIdx((challengeIdx + 1) % CHALLENGES.length)}
                className="px-4 py-2 rounded-xl bg-sky-500 text-slate-950 font-bold text-xs"
              >
                New Challenge
              </button>
            </div>
          </div>
        )}

        {tab === 'settings' && (
          <div className={`${cardClass} p-6 space-y-5 max-w-2xl`}>
            <h2 className="text-xl font-black">{t.settings}</h2>
            <div className="flex items-center justify-between py-2 border-b border-sky-400/15">
              <div>
                <div className="font-bold text-sm">Language / භාෂාව</div>
                <div className="text-xs opacity-70">Switch between English and Sinhala</div>
              </div>
              <button
                type="button"
                onClick={() => setLang(lang === 'en' ? 'si' : 'en')}
                className="px-4 py-2 rounded-xl bg-sky-500 text-slate-950 font-bold text-xs"
              >
                {lang === 'en' ? 'සිංහල' : 'English'}
              </button>
            </div>

            <div className="flex items-center justify-between py-2 border-b border-sky-400/15">
              <div>
                <div className="font-bold text-sm">Theme Appearance</div>
                <div className="text-xs opacity-70">Sky Blue Light or Deep Navy Dark mode</div>
              </div>
              <button
                type="button"
                onClick={() => setDarkMode(!darkMode)}
                className="px-4 py-2 rounded-xl bg-sky-500/15 border border-sky-400/30 font-bold text-xs"
              >
                {darkMode ? 'Switch to Light Mode' : 'Switch to Dark Mode'}
              </button>
            </div>

            {isDeveloper && (
              <button
                type="button"
                onClick={() => setTab('devpanel')}
                className="px-5 py-2.5 rounded-xl bg-gradient-to-r from-indigo-600 to-sky-600 text-white font-extrabold text-xs flex items-center gap-2"
              >
                <Terminal className="w-4 h-4" />
                <span>Open Exclusive Developer Control Panel</span>
              </button>
            )}
          </div>
        )}

        {tab === 'devpanel' && isDeveloper && (
          <div className="space-y-6">
            <div className={`${cardClass} p-6 flex flex-col md:flex-row md:items-center justify-between gap-4`}>
              <div>
                <div className="inline-flex items-center gap-1.5 px-3 py-1 rounded-full bg-indigo-500/20 text-indigo-400 text-xs font-black mb-2">
                  <Crown className="w-3.5 h-3.5" />
                  <span>FOUNDER • DEVELOPER • DESIGNER • SUPER ADMIN</span>
                </div>
                <h2 className="text-2xl font-black">Sasmitha Developer Control Panel</h2>
                <p className="text-xs opacity-75">
                  Full system control over SAHODARAYO members, customization, sessions, backups, and logs.
                </p>
              </div>
              {devNotice && (
                <div className="px-4 py-2 rounded-xl bg-emerald-500/15 border border-emerald-500/30 text-emerald-500 text-xs font-bold">
                  {devNotice}
                </div>
              )}
            </div>

            <div className="flex flex-wrap gap-2">
              {[
                { id: 'overview', label: 'Overview & Logs' },
                { id: 'members', label: 'Members & Sessions' },
                { id: 'customize', label: 'Website Customization' },
                { id: 'tools', label: 'Backup & System Tools' },
              ].map((st) => (
                <button
                  key={st.id}
                  type="button"
                  onClick={() => setDevSubTab(st.id)}
                  className={`px-4 py-2 rounded-xl text-xs font-bold transition ${
                    devSubTab === st.id
                      ? 'bg-indigo-600 text-white shadow'
                      : 'bg-sky-500/15 hover:bg-sky-500/25'
                  }`}
                >
                  {st.label}
                </button>
              ))}
            </div>

            {devSubTab === 'overview' && (
              <div className="grid grid-cols-1 lg:grid-cols-2 gap-5">
                <div className={`${cardClass} p-5 space-y-2`}>
                  <h3 className="font-extrabold text-base flex items-center gap-2">
                    <Activity className="w-4 h-4 text-sky-500" />
                    <span>System Status & Metrics</span>
                  </h3>
                  <div className="text-xs space-y-1.5 pt-2">
                    <div>Registered Members: {members.length}</div>
                    <div>Online Now: {onlineCount}</div>
                    <div>Memories Uploaded: {memories.length}</div>
                    <div>Scheduled Events: {events.length}</div>
                    <div>Trusted Sessions: {trustedSessions.filter((s) => !s.revoked).length}</div>
                    <div>Maintenance Mode: {config.maintenanceMode ? 'ON' : 'OFF'}</div>
                  </div>
                </div>

                <div className={`${cardClass} p-5 space-y-2`}>
                  <h3 className="font-extrabold text-base">Recent Activity Logs</h3>
                  <div className="space-y-2 max-h-64 overflow-y-auto text-xs">
                    {activityLogs.map((log, i) => (
                      <div key={i} className="p-2.5 rounded-xl bg-sky-500/10">
                        <div className="font-semibold">{log.action}</div>
                        <div className="text-[10px] opacity-65">{log.time}</div>
                      </div>
                    ))}
                  </div>
                </div>
              </div>
            )}

            {devSubTab === 'members' && (
              <div className="space-y-5">
                <form onSubmit={handleDevAddMember} className={`${cardClass} p-5 space-y-3`}>
                  <h3 className="font-extrabold text-base">Add Registered Member</h3>
                  <div className="grid grid-cols-1 sm:grid-cols-3 gap-3">
                    <input
                      type="text"
                      value={newMemberName}
                      onChange={(e) => setNewMemberName(e.target.value)}
                      placeholder="Member name"
                      className={inputClass}
                    />
                    <input
                      type="text"
                      value={newMemberRole}
                      onChange={(e) => setNewMemberRole(e.target.value)}
                      placeholder="Role"
                      className={inputClass}
                    />
                    <input
                      type="tel"
                      value={newMemberPhone}
                      onChange={(e) => setNewMemberPhone(e.target.value)}
                      placeholder="Phone (e.g. 0712345678)"
                      className={inputClass}
                    />
                  </div>
                  <button
                    type="submit"
                    className="px-4 py-2 rounded-xl bg-indigo-600 text-white font-bold text-xs"
                  >
                    Add Member
                  </button>
                </form>

                <div className={`${cardClass} p-5 space-y-3`}>
                  <h3 className="font-extrabold text-base">Manage Members & Hierarchy</h3>
                  <div className="space-y-2.5">
                    {members.map((m) => {
                      const protectedSuper = m.id === 'm-sasmitha' || m.tier === 'SUPER_ADMIN';
                      return (
                        <div
                          key={m.id}
                          className="p-3 rounded-2xl bg-sky-500/10 flex flex-wrap items-center justify-between gap-2 text-xs"
                        >
                          <div>
                            <span className="font-bold">{m.name}</span> •{' '}
                            <span className="opacity-75">{m.role}</span> •{' '}
                            <span className="opacity-60">{m.active !== false ? 'Active' : 'Disabled'}</span>
                          </div>
                          {!protectedSuper && (
                            <div className="flex items-center gap-2">
                              <button
                                type="button"
                                onClick={() =>
                                  setMembers(
                                    members.map((x) =>
                                      x.id === m.id ? { ...x, active: x.active === false } : x
                                    )
                                  )
                                }
                                className="px-2.5 py-1 rounded-lg bg-amber-500/20 text-amber-500 font-bold"
                              >
                                {m.active !== false ? 'Disable' : 'Restore'}
                              </button>
                              <button
                                type="button"
                                onClick={() =>
                                  triggerConfirm(
                                    `Remove ${m.name}?`,
                                    'This will remove the member from SAHODARAYO.',
                                    () => {
                                      setMembers(members.filter((x) => x.id !== m.id));
                                      onLogActivity(`Developer removed member: ${m.name}`);
                                    }
                                  )
                                }
                                className="px-2.5 py-1 rounded-lg bg-rose-500/20 text-rose-500 font-bold"
                              >
                                Remove
                              </button>
                            </div>
                          )}
                        </div>
                      );
                    })}
                  </div>
                </div>

                {trustedSessions.length > 0 && (
                  <div className={`${cardClass} p-5 space-y-2.5`}>
                    <h3 className="font-extrabold text-base">Trusted Device Sessions</h3>
                    {trustedSessions.map((ts) => (
                      <div
                        key={ts.id}
                        className="p-3 rounded-2xl bg-sky-500/10 flex items-center justify-between text-xs"
                      >
                        <div>
                          <span className="font-bold">{ts.memberName}</span> • {ts.deviceLabel || ts.id} •{' '}
                          <span>{ts.revoked ? 'Revoked' : 'Active'}</span>
                        </div>
                        {!ts.revoked && (
                          <button
                            type="button"
                            onClick={() =>
                              setTrustedSessions(
                                trustedSessions.map((s) =>
                                  s.id === ts.id ? { ...s, revoked: true } : s
                                )
                              )
                            }
                            className="px-2.5 py-1 rounded-lg bg-rose-500/20 text-rose-500 font-bold"
                          >
                            Revoke
                          </button>
                        )}
                      </div>
                    ))}
                  </div>
                )}
              </div>
            )}

            {devSubTab === 'customize' && (
              <div className={`${cardClass} p-5 space-y-4 max-w-2xl`}>
                <h3 className="font-extrabold text-base">Website & Group Customization</h3>
                <div className="grid grid-cols-1 sm:grid-cols-2 gap-3">
                  <div>
                    <label className="block text-xs font-bold mb-1">Group Name</label>
                    <input
                      type="text"
                      value={config.groupName}
                      onChange={(e) => setConfig({ ...config, groupName: e.target.value })}
                      className={inputClass}
                    />
                  </div>
                  <div>
                    <label className="block text-xs font-bold mb-1">Slogan / Tagline</label>
                    <input
                      type="text"
                      value={config.tagline}
                      onChange={(e) => setConfig({ ...config, tagline: e.target.value })}
                      className={inputClass}
                    />
                  </div>
                </div>
                <div>
                  <label className="block text-xs font-bold mb-1">Welcome Message</label>
                  <input
                    type="text"
                    value={config.welcomeMessage}
                    onChange={(e) => setConfig({ ...config, welcomeMessage: e.target.value })}
                    className={inputClass}
                  />
                </div>
                <div>
                  <label className="block text-xs font-bold mb-1">Replace Official Group Photo</label>
                  <input
                    type="file"
                    accept="image/*"
                    onChange={(e) =>
                      handleImageFile(e.target.files?.[0], (img) =>
                        setConfig({ ...config, groupPhoto: img })
                      )
                    }
                    className={inputClass}
                  />
                </div>
                <label className="flex items-center gap-2 text-xs font-bold cursor-pointer">
                  <input
                    type="checkbox"
                    checked={Boolean(config.maintenanceMode)}
                    onChange={(e) => setConfig({ ...config, maintenanceMode: e.target.checked })}
                    className="rounded accent-indigo-600 w-4 h-4"
                  />
                  <span>Enable Maintenance Mode</span>
                </label>
              </div>
            )}

            {devSubTab === 'tools' && (
              <div className={`${cardClass} p-5 space-y-4 max-w-xl`}>
                <h3 className="font-extrabold text-base">Backup & System Tools</h3>
                <div className="flex flex-wrap gap-3">
                  <button
                    type="button"
                    onClick={() => {
                      const payload = JSON.stringify(
                        { config, members, memories, wallPosts, events, polls, guestbook, announcements },
                        null,
                        2
                      );
                      if (hasDocument) {
                        const blob = new Blob([payload], { type: 'application/json' });
                        const url = URL.createObjectURL(blob);
                        const a = document.createElement('a');
                        a.href = url;
                        a.download = 'sahodaray-backup.json';
                        a.click();
                        URL.revokeObjectURL(url);
                      }
                      setDevNotice('Backup JSON exported.');
                    }}
                    className="px-4 py-2 rounded-xl bg-sky-500 text-slate-950 font-bold text-xs flex items-center gap-1.5"
                  >
                    <Download className="w-4 h-4" /> Export Backup JSON
                  </button>

                  <button
                    type="button"
                    onClick={() =>
                      triggerConfirm(
                        'Reset Demo Data?',
                        'This restores default initial community items while keeping Sasmitha protected.',
                        () => {
                          setMembers(INITIAL_MEMBERS);
                          setMemories(INITIAL_MEMORIES);
                          setWallPosts(INITIAL_WALL);
                          setEvents(INITIAL_EVENTS);
                          setPolls(INITIAL_POLLS);
                          setGuestbook(INITIAL_GUESTBOOK);
                          setAnnouncements(INITIAL_ANNOUNCEMENTS);
                          setConfig(INITIAL_CONFIG);
                          setDevNotice('Default data restored.');
                        }
                      )
                    }
                    className="px-4 py-2 rounded-xl bg-rose-500/20 text-rose-500 font-bold text-xs"
                  >
                    Reset to Default State
                  </button>
                </div>
              </div>
            )}

            {confirmAction && (
              <div className="fixed inset-0 z-50 bg-slate-950/70 backdrop-blur-sm flex items-center justify-center p-4">
                <div className={`${cardClass} max-w-sm w-full p-6 space-y-4`}>
                  <h4 className="font-extrabold text-base">{confirmAction.title}</h4>
                  <p className="text-xs opacity-80">{confirmAction.desc}</p>
                  <div className="flex justify-end gap-2">
                    <button
                      type="button"
                      onClick={() => setConfirmAction(null)}
                      className="px-3.5 py-2 rounded-xl bg-sky-500/15 text-xs font-bold"
                    >
                      Cancel
                    </button>
                    <button
                      type="button"
                      onClick={executeConfirmedAction}
                      className="px-3.5 py-2 rounded-xl bg-rose-500 text-white text-xs font-bold"
                    >
                      Confirm
                    </button>
                  </div>
                </div>
              </div>
            )}
          </div>
        )}
      </main>

      <nav
        className={`lg:hidden fixed bottom-0 inset-x-0 z-30 border-t backdrop-blur-xl px-1 py-1.5 flex items-center justify-around ${
          darkMode
            ? 'bg-slate-950/90 border-sky-400/20'
            : 'bg-white/90 border-sky-200'
        }`}
      >
        {navItems.slice(0, 5).map((item) => {
          const Icon = item.icon;
          const active = tab === item.id;
          return (
            <button
              key={item.id}
              type="button"
              onClick={() => setTab(item.id)}
              className={`flex flex-col items-center gap-0.5 px-2 py-1 rounded-xl text-[10px] font-bold ${
                active ? 'text-sky-500' : 'opacity-70'
              }`}
            >
              <Icon className="w-4 h-4" />
              <span className="truncate max-w-[60px]">{item.label}</span>
            </button>
          );
        })}
      </nav>
    </div>
  );
}

// ==========================================
// 7. ROOT APPLICATION WITH SPLASH & SESSION
// ==========================================
export default function App() {
  const [splashDone, setSplashDone] = useState(false);
  const [lang, setLang] = useState(() => safeGetStorage('sahodaray_lang', 'en'));
  const [darkMode, setDarkMode] = useState(() => safeGetStorage('sahodaray_dark', false));
  const [config, setConfig] = useState(() => ({
    ...INITIAL_CONFIG,
    ...safeGetStorage('sahodaray_config', {}),
  }));
  const [members, setMembers] = useState(() => safeGetStorage('sahodaray_members', INITIAL_MEMBERS));
  const [memories, setMemories] = useState(() =>
    safeGetStorage('sahodaray_memories', INITIAL_MEMORIES)
  );
  const [wallPosts, setWallPosts] = useState(() => safeGetStorage('sahodaray_wall', INITIAL_WALL));
  const [events, setEvents] = useState(() => safeGetStorage('sahodaray_events', INITIAL_EVENTS));
  const [polls, setPolls] = useState(() => safeGetStorage('sahodaray_polls', INITIAL_POLLS));
  const [guestbook, setGuestbook] = useState(() =>
    safeGetStorage('sahodaray_guestbook', INITIAL_GUESTBOOK)
  );
  const [announcements, setAnnouncements] = useState(() =>
    safeGetStorage('sahodaray_announcements', INITIAL_ANNOUNCEMENTS)
  );
  const [trustedSessions, setTrustedSessions] = useState(() =>
    safeGetStorage('sahodaray_trusted_sessions', [])
  );
  const [activityLogs, setActivityLogs] = useState(() =>
    safeGetStorage('sahodaray_activity_logs', [
      { action: 'SAHODARAYO portal initialized', time: new Date().toLocaleString() },
    ])
  );
  const [session, setSession] = useState(() => safeGetStorage('sahodaray_session', null));

  useEffect(() => {
    const t = setTimeout(() => setSplashDone(true), 750);
    return () => clearTimeout(t);
  }, []);

  useEffect(() => {
    safeSetStorage('sahodaray_lang', lang);
  }, [lang]);

  useEffect(() => {
    safeSetStorage('sahodaray_dark', darkMode);
  }, [darkMode]);

  useEffect(() => {
    safeSetStorage('sahodaray_config', config);
  }, [config]);

  useEffect(() => {
    safeSetStorage('sahodaray_members', members);
  }, [members]);

  useEffect(() => {
    safeSetStorage('sahodaray_memories', memories);
  }, [memories]);

  useEffect(() => {
    safeSetStorage('sahodaray_wall', wallPosts);
  }, [wallPosts]);

  useEffect(() => {
    safeSetStorage('sahodaray_events', events);
  }, [events]);

  useEffect(() => {
    safeSetStorage('sahodaray_polls', polls);
  }, [polls]);

  useEffect(() => {
    safeSetStorage('sahodaray_guestbook', guestbook);
  }, [guestbook]);

  useEffect(() => {
    safeSetStorage('sahodaray_announcements', announcements);
  }, [announcements]);

  useEffect(() => {
    safeSetStorage('sahodaray_trusted_sessions', trustedSessions);
  }, [trustedSessions]);

  const handleLogActivity = (action) => {
    setActivityLogs((prev) => {
      const next = [{ action, time: new Date().toLocaleString() }, ...prev].slice(0, 40);
      safeSetStorage('sahodaray_activity_logs', next);
      return next;
    });
  };

  const handleLoginSuccess = (newSession) => {
    setSession(newSession);
    safeSetStorage('sahodaray_session', newSession);

    if (newSession.rememberDevice && newSession.memberId) {
      const entry = {
        id: newSession.deviceId || 'ts-' + Date.now(),
        memberId: newSession.memberId,
        memberName: newSession.name,
        deviceLabel: newSession.deviceLabel || 'Trusted Device',
        expiresAt: Date.now() + 1000 * 60 * 60 * 24 * 30,
        revoked: false,
      };
      setTrustedSessions((prev) => [entry, ...prev.filter((s) => s.memberId !== newSession.memberId)]);
    }
  };

  const handleLogout = () => {
    setSession(null);
    safeRemoveStorage('sahodaray_session');
  };

  if (!splashDone) {
    return (
      <div className="min-h-screen flex flex-col items-center justify-center bg-gradient-to-br from-sky-950 via-sky-900 to-slate-950 text-sky-50 p-6">
        <img
          src={config.groupPhoto || DEFAULT_GROUP_PHOTO}
          alt={config.groupName}
          onError={(e) => {
            e.currentTarget.src = FALLBACK_AVATAR_SVG;
          }}
          className="w-24 h-24 rounded-full object-cover ring-4 ring-sky-400 shadow-2xl animate-pulse mb-4"
        />
        <div className="text-2xl font-black tracking-wider">{config.groupName}</div>
        <div className="text-xs text-sky-300 mt-1">{config.tagline}</div>
      </div>
    );
  }

  return (
    <ErrorBoundary>
      {!session ? (
        <LoginGate
          config={config}
          members={members}
          lang={lang}
          setLang={setLang}
          darkMode={darkMode}
          setDarkMode={setDarkMode}
          trustedSessions={trustedSessions}
          onLoginSuccess={handleLoginSuccess}
          onLogActivity={handleLogActivity}
        />
      ) : (
        <SahodarayoPortal
          session={session}
          onLogout={handleLogout}
          config={config}
          setConfig={setConfig}
          members={members}
          setMembers={setMembers}
          memories={memories}
          setMemories={setMemories}
          wallPosts={wallPosts}
          setWallPosts={setWallPosts}
          events={events}
          setEvents={setEvents}
          polls={polls}
          setPolls={setPolls}
          guestbook={guestbook}
          setGuestbook={setGuestbook}
          announcements={announcements}
          setAnnouncements={setAnnouncements}
          trustedSessions={trustedSessions}
          setTrustedSessions={setTrustedSessions}
          activityLogs={activityLogs}
          onLogActivity={handleLogActivity}
          lang={lang}
          setLang={setLang}
          darkMode={darkMode}
          setDarkMode={setDarkMode}
        />
      )}
    </ErrorBoundary>
  );
}
