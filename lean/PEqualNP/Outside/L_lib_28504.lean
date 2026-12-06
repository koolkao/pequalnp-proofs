import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28504

def Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C

def Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))

def Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))

abbrev Lit := ℕ × Bool
abbrev Cl := Finset Lit

def clause (l : List ℕ) : Cl :=
  (l.map (fun i => (i / 2, i % 2 == 1))).toFinset

def input := Cls (Ring 6 8) 0 4

def res (a b : Cl) (x : ℕ) := a.erase (x, true) ∪ b.erase (x, false)

def clean (c : Cl) := ∀ z ∈ c, (z.1, !z.2) ∉ c

-- Large numbers are assembled from 64-bit pieces, lowest piece first.
def cat : List ℕ → ℕ
  | [] => 0
  | a :: l => a + 18446744073709551616 * cat l

theorem noClash {c : Cl} (h : clean c) :
    ¬ ∃ y : ℕ, (y, true) ∈ c ∧ (y, false) ∈ c := by
  rintro ⟨y, hp, hn⟩
  exact h (y, true) hp hn

def traceLine (i : ℕ) : ℕ :=
  let q := i / 16
  (((if q < 18 then (if q < 9 then (if q < 4 then (if q < 2 then (if q < 1 then cat [0x240000000000002,0x4820100010000000,0xc0c00080000,0x58405000300,0x5000000141c001,0x100028000088a110,0x8c15000b00001626,0x1a2e20003000009,0xa8e19000d000,0xf00001e36300038,0x480000c922100,0x4250013000026465,0x2a4e6000500000d9,0x150000] else
    cat [0x67000580000e9629,0xf982d001700002e5,0x2f448000600000,0x8000109a31001900,0x1b0000366690006,0xa00070000119c350,0x9e39001d00003a6e,0x3e76b0007800012,0x13a03d001f000,0x2100003f64c00080,0x8800014a24100,0x445002300004686d,0x4a8ee0009000015a,0x250000]) else
    (if q < 3 then cat [0x6f0009800016a649,0x7a84d002700004e9,0x4f850000a00001,0x8000002a51002900,0x2b000056a71000a,0x2000b0000002c550,0x2e59002d00005aaf,0x5eb73000b800000,0x305d002f000,0x3100005fa54000c0,0xd800006458a00,0x78e00370000001a3,0x200400e0000074,0x390000] else
    cat [0x80c00e8000084992,0xa4d9a003b0000152,0x1d382c00f80000,0xb4f9e003f00,0x41000020223c010,0x4c01080000c51a20,0x53a6004300002548,0x29505c01100000d,0xe55aa0045000,0x4700002d586c0118,0xc01200000f57ae00,0x9b20049000030427,0x35688c0128000105,0x4b0000])) else
    (if q < 6 then (if q < 5 then cat [0x9c0130000115bb6,0x25dba004d0000397,0x3d78ac01380001,0x135fbe004f00,0x5100004062bc014,0xcc01480001461c20,0x63c6005300004588,0x4990dc015000015,0x1665ca0055000,0x5700004d98ec0158,0xc01600001767ce00,0x9d2005900005082f,0x55a90c0168000002,0x5b0000] else
    cat [0x11c0170000002bd6,0x2dda005d000059b,0x5db92c01780000,0x2fde005f00,0x61000060a33c018,0x4040040600000070,0x904002f00400000,0x2c14000801000,0x40000b030c56014,0x5a0200002c4c2164,0xca0205c0098c1304,0x1960c56028000345,0x548904916c0e0099,0xa0240740]) else
    (if q < 7 then cat [0x926a0981f0162445,0x8284db02808405c9,0x4056a312e0a82301,0x82601629c4a42509,0x280a005caf22a09,0x42d0a429017acccb,0xc8bbc2b0ac05da5,0x323440042d000,0x5e0000b8b14680b8,0x691780002e34c1a0,0x70b8580000e8e30,0xe97182d1b40003a3,0x363061ac6d0000,0x386d0300] else
    (if q < 8 then cat [0x65c51a0700000d99,0x1519146a1c00003,0x802e565cd1c00b00,0x85e0001517347104,0xc7402402a4c54c1c,0x5cb1d01000015272,0x952550101d403a58,0x3a6ea931d80f00d,0x7700e96274c76060,0x3116c000280d4040,0x11ec590000a1228,0x9220061f4000445,0x445890c07d0001,0x245b1f80] else
    cat [0x46100307e00c9214,0xc921628082000264,0xc000526d00308000,0xc1200b95a930700c,0x831dc0004e6cd20,0x6cd2141200b95a75,0xe9c4c8506003a6e,0x527450cc6e000,0x89000139d3483224,0x6e0d402d3e5cd214,0xce2203500b4f9c38,0x39f38890d402d527,0x4044e2283500b5,0x1c351600])))) else
    (if q < 13 then (if q < 11 then (if q < 10 then cat [0x278823c7f00010a0,0x17a03c3424402d4,0xc02f5a7902401400,0x81300f96a03c3424,0x4371f80254889724,0x5540e47500014172,0x53172c960240284c,0x39566d30e09700d,0x8900b561d50830ec,0x3d2440006084d0ec,0x9026c7e00018143c,0x823409b200000605,0x3d5c85026c3700c5,0x5c3c2700] else
    cat [0xc6090dc9d00c12a4,0xe0b228082780304,0xc039705d90f81e8d,0x49c01018a14c4125,0xc452740406251711,0xce81184f014e1c25,0xe3c684461228c584,0x4c88cd6a12051015,0x53016e5ca6c4905e,0x44136ecf7efac128,0xa612c4dbb3e63b98,0xa43b84c15405f9f3,0x5bb11ea13c51015e,0xb05114c0]) else
    (if q < 12 then cat [0xc4cb1d05d00a9313,0x5a2412c961740284,0x405a911690946001,0xc620176e49ac2718,0x42918805e9926514,0xaf0ac63014a84db,0x22418446190056a3,0x5c9116919060016,0x67017accaac65184,0x4c1a005da53a5128,0xa1d45f00a93239c,0x62750101e803a6eb,0x324a91c1047b00e1,0x24372040] else
    cat [0xc58b2588200a1322,0xe9729445e20c0324,0x402d427152101100,0x9300bd69c3c8c24,0xc8d24402d5284f23,0x84f2349300bd6a93,0xd6a73c8e24402d4e,0x3e5a5cf2389300b,0x9500f969c3c8b254,0x8d25403e5aa4f230,0x8f2389500f96a73c,0x42644362580314a8,0x284c8ca25c9e00c1,0x289717c0])) else
    (if q < 15 then (if q < 14 then cat [0xc4d30e09800d5315,0xd53222c981740354,0x37566cb2608200,0x89200b5621709922,0x89a25002f5ab0e26,0x8d71149f01018a33,0x5826609e07003f60,0x304860b260a200d,0x81010121448a0288,0xaa0a805eb7298294,0xad2a85401765ca94,0x1c2bcad1580519f3,0x5bb1169298af015e,0x8caf1840] else
    cat [0x84eb2a0b0016e3c6,0xa121348372c402a4,0xe3c6890520dcb200,0xcb5bb624c7a8482c,0x4212daf4e92f2d2b,0xae130b69f3a6499,0x2241a8482e28c78d,0xe4886d2b194b9b92,0xb4bd2a44588b907a,0x782f4036548ec2e8,0x15218bf00e172748,0x59c58c304802b427,0x3a528563101200bd,0x58c530c0]) else
    (if q < 16 then cat [0xea563183d00f57a9,0xf53a158c630c03a5,0x403d5e9d631ca000,0x47400f959758c80f,0x8ca04803e5671632,0xa5632c8500f95a95,0x95a758cb30c03e74,0x31508963308700f,0xcf00c142448cd304,0xe340036508d2280,0xca340c200d592648,0x2224837348035484,0x3562892254d300d5,0x48cd34c0] else
    (if q < 17 then cat [0xeb16350a000f5621,0xfd82558d50f403d5,0x40356091135ca100,0xcda00fd81848a036,0x8dc08e84d9729135,0xce6110dea33dfbeb,0x61c284de122bc584,0xec98f1ab378e0b71,0x8100c9524b4e02d6,0xe220403250909384,0xd13ac1600d99aa24,0xc27683f3b0034548,0x3956856330ed00f9,0x34993b80] else
    cat [0xe84d264ef00e57ab,0xe9baf50ef1e803a6,0x403c565d43c47a00,0x4f600f9cab78433d,0x4d33d803e6eacd26,0xa553d81a00f9da93,0x9d3778433dc03c56,0x3e769d43dc7a00f,0xf900f15a754f8068,0xa43e804062a1e10c,0x1135cfb00fd82840,0x42344fb05803666a,0x356491a0fcfc00d1,0x48bf3f40]))))) else
    (if q < 27 then (if q < 22 then (if q < 20 then (if q < 19 then cat [0x88893f4db0101aa4,0x1ab168fe0580334,0x403d788502910001,0x1a00ed621544340,0x44340803d78bde40,0xc1e4041a00ed7ac5,0xd824490236403f6a,0x3464a9a40c1600c,0x7800f1d17450d42c,0x1406803e76e5544c,0x5e10d1600f1bab55,0xd2978f045c03b5ea,0x3b4e85545c1100f1,0x78f24680] else
    cat [0x49de3cd1a00ed7a7,0xf1c27551a1ec03c7,0x3464a15468bf00,0xd2000d5a32451e43,0x920058040669110f,0x8510d92200cd8a26,0xdcaf550f49403b72,0x3362c154412700e,0x2900fd9b0449e4a4,0x144a804268a9135d,0xdd1092b0125d1760,0xf39712b10c0497ce,0x3c74ddd4ac190129,0x552c2f80]) else
    (if q < 21 then cat [0x89dc0612f0129e29,0x25d2770184c804a7,0x4268a1d1093201,0x934010592860144d,0x144d40426ad190f,0xc590f9350105ab26,0x59a244d64d804066,0x49768584d83f010,0x190129ca1713710c,0x3810c04976bdd4dc,0x1d4e0190129caf71,0xb2a653905404262c,0x49705d94313c0109,0x70a34f40] else
    cat [0xcdde0693e9d2603b,0x29e37713e46404a7,0x404a5ea5c0614001,0xd4201293a1752d50,0x53050804a5e9dd4b,0xa1c105430125c277,0x5422651d5100426c,0x4180a183e545010,0x468b12135611b514,0x451062c26ed1911d,0x583fd470105aa269,0xbb2612251c04180d,0x4180cda518418b05,0x61470fc0])) else
    (if q < 24 then (if q < 23 then cat [0xa8595201e8d0e0a2,0x29ba175494900497,0xa74b92bdc5291201,0xd260125eaf754b08,0x14c44c04a6ebdd52,0x5d85341c0109fb07,0xa3be6c4954004990,0x487cddb54420012,0x20012a3bc9049548,0x4954c04878ddb548,0xd454d0d94d99af90,0x427515353e5426cb,0x47709db125570126,0x91560800] else
    cat [0x6a1048d5982f5e28,0x420a841495664c17,0x4f80a1f1355a01,0x418b05ba2815909,0xc4d57805082d5a57,0xce057424013e0357,0xe0337c4d58005082,0x4a8e86057c24013,0x459b25faf6d62080,0x6505e5466abde590,0xdb59420012a3af6d,0xfbb90495980486eb,0x4f84c1752d679309,0x7d660900]) else
    (if q < 25 then cat [0xec20135670141fb0,0x2a3c02d674164c87,0x40477cede069699d,0x4179119f35913d5a,0xd6943c0487c9db5a,0xd5d12d6b9b325476,0x1e276d6b05e44678,0x4c86ccdb5ad33012,0x5501213a14d6e47a,0x6e5580485e9e45b9,0x935bd448f09c3491,0xc224d6f5163c170c,0x5068a135bd598f05,0x81725100] else
    (if q < 26 then cat [0x10205c9580141b28,0x3d8284d6e5d27c99,0xc04f6ac1f4717401,0x979013d9b07d275d,0x1495e80477685f4e,0xfe45857a011dea19,0xddaf5d7c59e54784,0x477abe452d7d011,0x179119aaf91645f4,0x256027c27af1b5f4,0x9752d809f2613b5d,0x3b5d7c6027ca8f0,0x4180f9e069849d1e,0x4d8556a4] else
    cat [0x4853615749f2203e,0x264304d8a5164416,0xe3c27eed35b9939f,0x4459b1dfaf5d9859,0xcab13aec17ef9e66,0xca5370adbb3e53b9,0xa3bc84a23923c682,0x8c784ce43956bbd3,0xe9b9220b488a73a2,0x613a8c17efa13a4,0x605dd08af422b39d,0xa2850856edc584d,0xce92be1580e48f1a,0x956339e7])))) else
    (if q < 31 then (if q < 29 then (if q < 28 then cat [0x4d975b1959f29b33,0x5ebc5d6d6027ca8,0xa4c882ed36217191,0xd949f2a3354d6e5c,0xd7e54674984ed75e,0x1d75e9829b2643f7,0x2333950561e84d95,0x3c584d1a2a58a932,0x8e8f160b26d5b636,0x7463e3c58289b579,0x626e9a8011e0b26d,0x218dbc688041648,0x4782898291be0106,0x89bb6bc0] else
    cat [0xf05026dc0011e0b0,0x1e0bb417970004a8,0x4782f50655c001,0x9c0011e0c0419670,0x1c059c0477ec106f,0xfe070180013e3b08,0xe54781c166004a8e,0x477eee07059e013,0xb401260bb81c2690,0xc36cc0417af23709,0xa071024013e3c08d,0x3bf8dc468004180f,0x4f92c17691c60136,0x8dc668c0]) else
    (if q < 30 then cat [0x51df71d83013a547,0x3a3bb9dc86e004d9,0x404f92edf7259f01,0x9b6013a4bb81ca67,0x1cb67004f7af2072,0xfa373192013e4c08,0x60be8dcc68404f80,0x5182f9f695ce017,0xcd013e6c77dab738,0xce6dc04d92fdf739,0xd76bdd0013e7498d,0x54599d1744000951,0x5db91e3774eb017a,0x90b47780] else
    cat [0xf1a4391de0176c47,0x7a747910977805d8,0xc05d9eedd749a901,0xe6017a74991d369,0xcab76005d9ef9d75,0x5e70dd901763c17,0xa6c779c37680518f,0x529b1e776823017,0xd7013e6c99dda2dc,0xbb78c0529d1df76d,0x5d78dd601767bdb8,0x3b3982279405ea12,0xbd1e079daa0146,0x99e878c0])) else
    (if q < 33 then (if q < 32 then cat [0x11ee77df00002e47,0x23c6b9e07c0000b,0x8f06e785f000,0xba0002e45b9e67c,0xdf06ac05c82d237c,0xd237c4610002c458,0x9f3589b97cc04784,0x4678d637c985011,0x9b0119aaf8df2620,0xf26e40498cce37c9,0xed6b5f501161358d,0x7c9adac7dc0508ac,0x4f6cce67a9dd0002,0x91fe6c40] else
    cat [0xcd647f9b2013e136,0x294791fe6d404f8,0x8000bb3e67a5ec00,0x9ee0002f4979ec79,0x204370000bd6e77f,0x3e4811df0002f459,0x27c5ba03818000b7,0x8ecee80e07000,0xf800023c2a1ee80c,0xf382c000011d9825,0xe382d6f00024a781,0xe278e0b6180007c9,0x5e9e382d890001,0x8e0b6300]) else
    (if q < 34 then cat [0x2ce7821fe00022b3,0x27b58a107f00009,0x9ece28220200,0xa0100027c26a1280,0xe125d800082d5a84,0xd6784d7800020b39,0x2e4182157f40008a,0x7cd59859f6000,0xfa0001e358a177e4,0x177ec0006abe285d,0xe0862150002e4f8a,0xf4db607874000013,0x7ec27874230002,0x9e1d6040] else
    (if q < 35 then cat [0xca27875900001a28,0x24b49e1d6440006,0x80007cd938322100,0xa220001e364e0d88,0xe0f8880006cbd383,0x2d98462300000494,0x3e9226374000bb,0x9d01a86624000,0x25000003c781a8a4,0x4b8ac0009b31a86a,0xda86e26000002f74,0x4e5e2c88000000f,0x179f8b62a0000,0x9a1e8bc0] else
    cat [0x136e89e30000004b,0x96308b00000,0x268c62f00])))))) : ℕ) >>> (54 * (i % 16))) % (2 ^ 54)

def readLits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, m => if m = 0 then [] else (m % 128 - 1) :: readLits f (m / 128)

def line (i : ℕ) : Cl × ℕ × ℕ × ℕ :=
  let m := traceLine i
  (clause (readLits 4 (m % 268435456)),(m >>> 28) % 1024,(m >>> 38) % 1024,m >>> 48)

def upperOK (i : ℕ) : Bool :=
  let (c,p,q,x) := line i
  if p = 0 then decide (input[q]? = some c)
  else
    let a := (line (p - 1)).1
    let b := (line q).1
    decide (p - 1 < i ∧ q < i ∧ (x, true) ∈ a ∧ (x, false) ∈ b ∧
      res a b x = c ∧ c.card ≤ 6 ∧ ∀ z ∈ c, (z.1, !z.2) ∉ c)

theorem upperSound (i : ℕ) (h : ∀ j ≤ i, upperOK j = true) :
    Der input 6 (line i).1 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨c,p,q,x,he⟩ : ∃ c p q x, line i = (c,p,q,x) := by
      exact ⟨_,_,_,_,rfl⟩
    have ht := h i le_rfl
    rw [upperOK, he] at ht
    change (if p = 0 then _ else _) = true at ht
    simp only [he]
    split at ht
    · have hm := List.mem_of_getElem? (of_decide_eq_true ht)
      intro R hi _
      exact hi c hm
    · obtain ⟨hp,hq,hpos,hneg,hc,hw,hn⟩ := of_decide_eq_true ht
      intro R hi hr
      have ha := ih _ hp (fun j hj => h j (by omega)) R hi hr
      have hb := ih _ hq (fun j hj => h j (by omega)) R hi hr
      rw [← hc] at hw hn ⊢
      exact hr _ _ x ha hb hpos hneg (noClash hn) hw

def lineOK (j : ℕ) : Bool := decide (563 ≤ j) || upperOK j

def chunkOK (k : ℕ) : Bool := (List.range' (400 * k) 400).all lineOK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk0 : chunkOK 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1 : chunkOK 1 = true := by decide +kernel

theorem upperChecked (j : ℕ) (hj : j < 563) : upperOK j = true := by
  have key : ∀ k < 2, chunkOK k = true := by
    intro k hk
    interval_cases k
    · exact chunk0
    · exact chunk1
  have hc := key (j / 400) (by omega)
  unfold chunkOK at hc
  have hl := List.all_eq_true.mp hc j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  unfold lineOK at hl
  rcases Bool.or_eq_true_iff.mp hl with h | h
  · exact absurd (of_decide_eq_true h) (by omega)
  · exact h

theorem upper : Der input 6 ∅ := by
  apply upperSound 562
  intro j hj
  exact upperChecked j (by omega)

end PEqualNP.Outside.L_lib_28504

theorem PEqualNP.Outside.L_lib_28504 : 
¬ (let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C
let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
¬ Der (Cls (Ring 6 8) 0 4) 6 ∅) := by
  exact fun h => h PEqualNP.Outside.L_lib_28504.upper
