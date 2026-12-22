import PIQEC.DualLPFast

/-! Exact Rational 2-Copy SU(2) LP Infeasibility Proofs for `d = 8`, `n ∈ [1..20]`. -/

namespace PIQEC.DualLP8A

open PIQEC.QRep PIQEC.DualLP PIQEC.DualLPFast

def lpCert8_1 : LPFarkasCert :=
  { n := 1, d := 8, K := 2,
    u := [(.sumP, ⟨-10, 0⟩), (.sumSwapP, ⟨23, 9⟩), (.kl 0, ⟨10, 0⟩), (.kl 1, ⟨32, 4⟩)],
    v := [(.comp2Q 1, ⟨1, 0⟩)] }
def lpCert8_2 : LPFarkasCert :=
  { n := 2, d := 8, K := 2,
    u := [(.sumP, ⟨-10, 0⟩), (.sumSwapP, ⟨19, 6⟩), (.kl 0, ⟨10, 0⟩), (.kl 1, ⟨83, 13⟩), (.kl 2, ⟨83, 13⟩)],
    v := [(.comp2P 1, ⟨1, 0⟩)] }
def lpCert8_3 : LPFarkasCert :=
  { n := 3, d := 8, K := 2,
    u := [(.sumP, ⟨-10, 0⟩), (.sumSwapP, ⟨115, 35⟩), (.kl 0, ⟨10, 0⟩), (.kl 1, ⟨307, 53⟩), (.kl 2, ⟨158, 26⟩), (.kl 3, ⟨307, 53⟩)],
    v := [(.p 2, ⟨1, 0⟩)] }
def lpCert8_4 : LPFarkasCert :=
  { n := 4, d := 8, K := 2,
    u := [(.sumP, ⟨-10, 0⟩), (.sumSwapP, ⟨193, 54⟩), (.kl 0, ⟨10, 0⟩), (.kl 1, ⟨907, 164⟩), (.kl 2, ⟨317, 54⟩), (.kl 3, ⟨623, 109⟩), (.kl 4, ⟨365, 65⟩)],
    v := [(.p 3, ⟨1, 0⟩)] }
def lpCert8_5 : LPFarkasCert :=
  { n := 5, d := 8, K := 2,
    u := [(.sumP, ⟨-115915, 11591⟩), (.sumSwapP, ⟨10811, 2897⟩), (.kl 0, ⟨10, 0⟩), (.kl 1, ⟨1477, 275⟩), (.kl 2, ⟨2740, 482⟩), (.kl 3, ⟨1819, 321⟩), (.kl 4, ⟨1773, 321⟩), (.kl 5, ⟨125, 22⟩)],
    v := [(.p 4, ⟨1, 0⟩)] }
def lpCert8_6 : LPFarkasCert :=
  { n := 6, d := 8, K := 2,
    u := [(.sumP, ⟨-39481, 3947⟩), (.sumSwapP, ⟨2197, 563⟩), (.kl 0, ⟨10, 0⟩), (.kl 1, ⟨15508, 2960⟩), (.kl 2, ⟨1838, 328⟩), (.kl 3, ⟨66685, 11843⟩), (.kl 4, ⟨21727, 3947⟩), (.kl 5, ⟨32003, 5921⟩), (.kl 6, ⟨505, 93⟩)],
    v := [(.p 5, ⟨1, 0⟩)] }
def lpCert8_7 : LPFarkasCert :=
  { n := 7, d := 8, K := 2,
    u := [(.sumP, ⟨-158401, 15839⟩), (.sumSwapP, ⟨6371, 1583⟩), (.kl 0, ⟨10, 0⟩), (.kl 1, ⟨283, 54⟩), (.kl 2, ⟨10903, 1979⟩), (.kl 3, ⟨5549, 989⟩), (.kl 4, ⟨10903, 1979⟩), (.kl 5, ⟨5339, 989⟩), (.kl 6, ⟨10573, 1979⟩), (.kl 7, ⟨293, 54⟩)],
    v := [(.p 6, ⟨1, 0⟩)] }
def lpCert8_8 : LPFarkasCert :=
  { n := 8, d := 8, K := 2,
    u := [(.sumP, ⟨-68, 44⟩), (.sumSwapP, ⟨112, 44⟩), (.kl 0, ⟨-10, 0⟩), (.kl 1, ⟨13, 17⟩), (.kl 2, ⟨11, 29⟩), (.kl 3, ⟨1, 2⟩), (.kl 4, ⟨13, 44⟩), (.kl 5, ⟨7, 29⟩), (.kl 6, ⟨1, 5⟩), (.kl 7, ⟨4, 44⟩)],
    v := [(.A 1, ⟨1, 0⟩)] }
def lpCert8_9 : LPFarkasCert :=
  { n := 9, d := 8, K := 2,
    u := [(.sumP, ⟨5771, 8029⟩), (.sumSwapP, ⟨-7229, 4014⟩), (.kl 0, ⟨10, 0⟩), (.kl 1, ⟨45, 72⟩), (.kl 2, ⟨39, 145⟩), (.kl 3, ⟨325, 1605⟩), (.kl 4, ⟨377, 1605⟩), (.kl 5, ⟨295, 1605⟩), (.kl 6, ⟨150, 802⟩), (.kl 7, ⟨102, 802⟩)],
    v := [(.A 1, ⟨60, 72⟩), (.A 4, ⟨13, 72⟩)] }
def lpCert8_10 : LPFarkasCert :=
  { n := 10, d := 8, K := 2,
    u := [(.sumP, ⟨-9664, 9008⟩), (.sumSwapP, ⟨17480, 9008⟩), (.kl 0, ⟨-10, 0⟩), (.kl 1, ⟨1265, 2456⟩), (.kl 2, ⟨902, 2834⟩), (.kl 3, ⟨16, 80⟩), (.kl 4, ⟨92, 566⟩), (.kl 5, ⟨1024, 7370⟩), (.kl 6, ⟨646, 7370⟩), (.kl 7, ⟨68, 1754⟩)],
    v := [(.A 1, ⟨66, 90⟩), (.A 2, ⟨11, 44⟩), (.A 5, ⟨2, 62⟩)] }
def lpCert8_11 : LPFarkasCert :=
  { n := 11, d := 8, K := 2,
    u := [(.sumP, ⟨6973, 9944⟩), (.sumSwapP, ⟨-3106, 1988⟩), (.kl 0, ⟨10, 0⟩), (.kl 1, ⟨8, 16⟩), (.kl 2, ⟨112, 424⟩), (.kl 3, ⟨3458, 25244⟩), (.kl 4, ⟨3164, 25244⟩), (.kl 5, ⟨2944, 19304⟩), (.kl 6, ⟨272, 2144⟩), (.kl 7, ⟨532, 10724⟩)],
    v := [(.A 1, ⟨54, 84⟩), (.A 2, ⟨98, 424⟩), (.A 5, ⟨4, 54⟩), (.A 6, ⟨4, 64⟩)] }
def lpCert8_12 : LPFarkasCert :=
  { n := 12, d := 8, K := 2,
    u := [(.sumP, ⟨1323027, 1992535⟩), (.sumSwapP, ⟨-1440771, 996267⟩), (.kl 0, ⟨10, 0⟩), (.kl 1, ⟨15719, 37535⟩), (.kl 2, ⟨18265, 87583⟩), (.kl 3, ⟨6081, 60213⟩), (.kl 4, ⟨335, 3541⟩), (.kl 5, ⟨6367, 52623⟩), (.kl 6, ⟨344717, 2578575⟩), (.kl 7, ⟨25175, 276275⟩)],
    v := [(.A 1, ⟨6751, 12511⟩), (.A 2, ⟨2705, 12511⟩), (.A 5, ⟨413, 4047⟩), (.A 6, ⟨23237, 234415⟩), (.A 9, ⟨1, 22⟩)] }
def lpCert8_13 : LPFarkasCert :=
  { n := 13, d := 8, K := 2,
    u := [(.sumP, ⟨1883071, 2979787⟩), (.sumSwapP, ⟨-4053461, 2979787⟩), (.kl 0, ⟨10, 0⟩), (.kl 1, ⟨2159121, 5533891⟩), (.kl 2, ⟨390071, 1383472⟩), (.kl 3, ⟨3024759, 15218202⟩), (.kl 4, ⟨2035444, 15218202⟩), (.kl 5, ⟨16828946, 197836638⟩), (.kl 6, ⟨12802105, 197836638⟩), (.kl 7, ⟨1208267, 28262376⟩)],
    v := [(.A 1, ⟨428307, 790555⟩), (.A 2, ⟨815199, 2569306⟩), (.A 3, ⟨142851, 1383472⟩), (.A 6, ⟨200355, 17985148⟩), (.A 10, ⟨20634, 781962⟩), (.BmA 9, ⟨1, 8592⟩)] }
def lpCert8_14 : LPFarkasCert :=
  { n := 14, d := 8, K := 2,
    u := [(.sumP, ⟨15673321537, 28792322099⟩), (.sumSwapP, ⟨-1414280381, 1151692883⟩), (.kl 0, ⟨10, 0⟩), (.kl 1, ⟨1607552596, 2399360174⟩), (.kl 2, ⟨2878633732, 5598507074⟩), (.kl 3, ⟨18774562136, 50386563674⟩), (.kl 4, ⟨3269485249, 13436416979⟩), (.kl 5, ⟨2834703556, 18715009364⟩), (.kl 6, ⟨151495016, 1247667290⟩), (.kl 7, ⟨7712503883, 93575046824⟩)],
    v := [(.p 8, ⟨2729065, 191948813⟩), (.A 1, ⟨2321519213, 2399360174⟩), (.A 2, ⟨506051206, 799786724⟩), (.A 3, ⟨1491332191, 7464676099⟩), (.A 11, ⟨5941585, 127965875⟩), (.BmA 10, ⟨49852067, 2015462546⟩), (.BmA 12, ⟨1, 99⟩)] }
def lpCert8_15 : LPFarkasCert :=
  { n := 15, d := 8, K := 2,
    u := [(.sumP, ⟨-36521805419, 51957412159⟩), (.sumSwapP, ⟨17072091218353, 12989353039999⟩), (.kl 0, ⟨-10, 0⟩), (.kl 1, ⟨4103642948951, 8118345649999⟩), (.kl 2, ⟨3421195149483, 8118345649999⟩), (.kl 3, ⟨119505923349, 427281349999⟩), (.kl 4, ⟨160399097, 928872499⟩), (.kl 5, ⟨7072798677, 55546575499⟩), (.kl 6, ⟨12826857267, 138866438749⟩), (.kl 7, ⟨2357599559, 60376712499⟩)],
    v := [(.p 10, ⟨7454109, 92887249⟩), (.A 1, ⟨5452189896699, 8118345649999⟩), (.A 2, ⟨775678512141, 1623669129999⟩), (.A 3, ⟨3965857767, 18577449999⟩), (.A 4, ⟨2339750199, 55546575499⟩), (.A 8, ⟨109361259, 24150684999⟩), (.A 12, ⟨11495358, 1161090624⟩), (.BmA 10, ⟨1, 999⟩)] }
def lpCert8_16 : LPFarkasCert :=
  { n := 16, d := 8, K := 2,
    u := [(.sumP, ⟨1405364497503868, 2580808515969674⟩), (.sumSwapP, ⟨-2942901423700684, 2580808515969674⟩), (.kl 0, ⟨10, 0⟩), (.kl 1, ⟨28724722950236, 91087359387164⟩), (.kl 2, ⟨19903959455341, 72869887509731⟩), (.kl 3, ⟨77414424914773, 425074343806769⟩), (.kl 4, ⟨33448204276357, 303624531290549⟩), (.kl 5, ⟨1708829054567, 20241635419369⟩), (.kl 6, ⟨1045365567961, 15841279893419⟩), (.kl 7, ⟨572364707111, 19801599866774⟩)],
    v := [(.p 11, ⟨4426251495, 65295598126⟩), (.A 1, ⟨21251303451404, 50604088548424⟩), (.A 2, ⟨16024270450244, 50604088548424⟩), (.A 3, ⟨7587061737238, 50604088548424⟩), (.A 4, ⟨4929940198573, 151812265645274⟩), (.A 9, ⟨42194029801, 24289962503243⟩), (.A 10, ⟨32831322403, 6160497736329⟩), (.A 13, ⟨2074502573297, 364349437548659⟩), (.BmA 14, ⟨4, 9144⟩)] }
def lpCert8_17 : LPFarkasCert :=
  { n := 17, d := 8, K := 2,
    u := [(.sumP, ⟨375943873926883, 731185520461289⟩), (.sumSwapP, ⟨-156872594528545, 146237104092257⟩), (.kl 0, ⟨10, 0⟩), (.kl 1, ⟨234117115882253, 731185520461289⟩), (.kl 2, ⟨63693754707137, 243728506820429⟩), (.kl 3, ⟨166382785124834, 853049773871504⟩), (.kl 4, ⟨1089437914024351, 8043040725074189⟩), (.kl 5, ⟨107523227800711, 1340506787512364⟩), (.kl 6, ⟨35920008592, 887165312714⟩), (.kl 7, ⟨2269889736169, 146237104092257⟩)],
    v := [(.p 6, ⟨5168986765, 902698173408⟩), (.q 10, ⟨24078834596, 56869984924766⟩), (.A 1, ⟨6016419663595, 16248567121361⟩), (.A 2, ⟨258582984022, 902698173408⟩), (.A 3, ⟨21199643328671, 113739969849533⟩), (.A 4, ⟨1390600324003, 13540472601134⟩), (.A 5, ⟨29761362343193, 893671191674909⟩), (.A 9, ⟨15676851359, 1805396346817⟩), (.A 10, ⟨160381239188, 56869984924766⟩), (.BmA 15, ⟨2, 686⟩)] }
def lpCert8_18 : LPFarkasCert :=
  { n := 18, d := 8, K := 2,
    u := [(.sumP, ⟨6237953736527593, 12752185109782999⟩), (.sumSwapP, ⟨-3374148025060979, 3315568128543579⟩), (.kl 0, ⟨10, 0⟩), (.kl 1, ⟨290636384192340853, 942319362849227999⟩), (.kl 2, ⟨183456065472618139, 732915059993843999⟩), (.kl 3, ⟨415128242618367157, 2198745179981531999⟩), (.kl 4, ⟨896954117492770613, 6596235539944595999⟩), (.kl 5, ⟨5254354347069161, 62821290856615199⟩), (.kl 6, ⟨38565934778183, 837617211421535⟩), (.kl 7, ⟨2880487222217, 144972209669111⟩)],
    v := [(.p 7, ⟨435254674877, 48324069889703⟩), (.A 1, ⟨514381005185797, 1447495181027999⟩), (.A 2, ⟨205091878325830361, 732915059993843999⟩), (.A 3, ⟨410374873643514043, 2198745179981531999⟩), (.A 4, ⟨713122853671755901, 6596235539944595999⟩), (.A 5, ⟨402741232676221, 11218087652966999⟩), (.A 9, ⟨217587344126757, 18792693845995999⟩), (.A 10, ⟨40357279389187, 5054586620647199⟩), (.A 11, ⟨14903028461, 7776287108687⟩), (.A 15, ⟨324911660689, 257887072481999⟩), (.BmA 16, ⟨1, 335⟩)] }
def lpCert8_19 : LPFarkasCert :=
  { n := 19, d := 8, K := 2,
    u := [(.sumP, ⟨-6318455900768483, 11328517142349999⟩), (.sumSwapP, ⟨239218579556540591, 226570342846999999⟩), (.kl 0, ⟨-10, 0⟩), (.kl 1, ⟨79815629897895817, 158599239992899999⟩), (.kl 2, ⟨199313993649650891, 475797719978699999⟩), (.kl 3, ⟨52570379106070617, 158599239992899999⟩), (.kl 4, ⟨2318875403436007, 9912452499556249⟩), (.kl 5, ⟨22253945063481, 158599239992899⟩), (.kl 6, ⟨1349910489614, 16992775713524⟩), (.kl 7, ⟨3669671678673, 113285171423499⟩)],
    v := [(.p 8, ⟨36816510159, 3106206313224⟩), (.A 1, ⟨89886007925078583, 158599239992899999⟩), (.A 2, ⟨73248692153016743, 158599239992899999⟩), (.A 3, ⟨51046713985230183, 158599239992899999⟩), (.A 4, ⟨1983621401544653, 9912452499556249⟩), (.A 5, ⟨256893175517871, 2696187079879299⟩), (.A 6, ⟨2179670498974, 96292395709974⟩), (.A 9, ⟨40083235533, 19531926107499⟩), (.A 10, ⟨670488741223, 66408548765499⟩), (.A 11, ⟨1012868701, 257065350059⟩), (.A 15, ⟨390999855169, 58595778322499⟩), (.A 16, ⟨1, 99⟩)] }
def lpCert8_20 : LPFarkasCert :=
  { n := 20, d := 8, K := 2,
    u := [(.sumP, ⟨3064686315793316, 6876221235593324⟩), (.sumSwapP, ⟨-464958625364438083, 504240416538371204⟩), (.kl 0, ⟨10, 0⟩), (.kl 1, ⟨1776928950580169319, 6330290943555309499⟩), (.kl 2, ⟨1501977627370269531, 6330290943555309499⟩), (.kl 3, ⟨304129447055446636, 1582572735888827374⟩), (.kl 4, ⟨1110786703978299, 8192141221071576⟩), (.kl 5, ⟨13906881087681037, 163842824421431539⟩), (.kl 6, ⟨2117530203746157, 40960706105357884⟩), (.kl 7, ⟨1822123978893, 83889357852574⟩)],
    v := [(.A 1, ⟨1990285613007152367, 6330290943555309499⟩), (.A 2, ⟨1697217380458742199, 6330290943555309499⟩), (.A 3, ⟨43134991135350864, 226081819412689624⟩), (.A 4, ⟨82183153764228813, 696332003791084044⟩), (.A 5, ⟨8290861265902722, 139266400758216808⟩), (.A 6, ⟨226563142531285089, 13926640075821680899⟩), (.A 10, ⟨4102120768995, 619650281460363⟩), (.A 11, ⟨3669676383168, 458414749039554⟩), (.A 12, ⟨1259780688, 148835957480374⟩), (.A 16, ⟨19013544593496, 2292073745197774⟩), (.A 17, ⟨47589522124383, 10210146683153724⟩), (.BmA 9, ⟨36680754771, 25456081003539⟩), (.BmA 13, ⟨1, 294⟩)] }

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
lemma lpCert8_1_valid : checkLPFarkasCertFast lpCert8_1 = true := by decide +kernel
lemma lpCert8_2_valid : checkLPFarkasCertFast lpCert8_2 = true := by decide +kernel
lemma lpCert8_3_valid : checkLPFarkasCertFast lpCert8_3 = true := by decide +kernel
lemma lpCert8_4_valid : checkLPFarkasCertFast lpCert8_4 = true := by decide +kernel
lemma lpCert8_5_valid : checkLPFarkasCertFast lpCert8_5 = true := by decide +kernel
lemma lpCert8_6_valid : checkLPFarkasCertFast lpCert8_6 = true := by decide +kernel
lemma lpCert8_7_valid : checkLPFarkasCertFast lpCert8_7 = true := by decide +kernel
lemma lpCert8_8_valid : checkLPFarkasCertFast lpCert8_8 = true := by decide +kernel
lemma lpCert8_9_valid : checkLPFarkasCertFast lpCert8_9 = true := by decide +kernel
lemma lpCert8_10_valid : checkLPFarkasCertFast lpCert8_10 = true := by decide +kernel
lemma lpCert8_11_valid : checkLPFarkasCertFast lpCert8_11 = true := by decide +kernel
lemma lpCert8_12_valid : checkLPFarkasCertFast lpCert8_12 = true := by decide +kernel
lemma lpCert8_13_valid : checkLPFarkasCertFast lpCert8_13 = true := by decide +kernel
lemma lpCert8_14_valid : checkLPFarkasCertFast lpCert8_14 = true := by decide +kernel
lemma lpCert8_15_valid : checkLPFarkasCertFast lpCert8_15 = true := by decide +kernel
lemma lpCert8_16_valid : checkLPFarkasCertFast lpCert8_16 = true := by decide +kernel
lemma lpCert8_17_valid : checkLPFarkasCertFast lpCert8_17 = true := by decide +kernel
lemma lpCert8_18_valid : checkLPFarkasCertFast lpCert8_18 = true := by decide +kernel
lemma lpCert8_19_valid : checkLPFarkasCertFast lpCert8_19 = true := by decide +kernel
lemma lpCert8_20_valid : checkLPFarkasCertFast lpCert8_20 = true := by decide +kernel

theorem lp_infeasible_d8_n1 : ¬ LPFeasible 1 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_1 lpCert8_1_valid
theorem lp_infeasible_d8_n2 : ¬ LPFeasible 2 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_2 lpCert8_2_valid
theorem lp_infeasible_d8_n3 : ¬ LPFeasible 3 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_3 lpCert8_3_valid
theorem lp_infeasible_d8_n4 : ¬ LPFeasible 4 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_4 lpCert8_4_valid
theorem lp_infeasible_d8_n5 : ¬ LPFeasible 5 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_5 lpCert8_5_valid
theorem lp_infeasible_d8_n6 : ¬ LPFeasible 6 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_6 lpCert8_6_valid
theorem lp_infeasible_d8_n7 : ¬ LPFeasible 7 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_7 lpCert8_7_valid
theorem lp_infeasible_d8_n8 : ¬ LPFeasible 8 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_8 lpCert8_8_valid
theorem lp_infeasible_d8_n9 : ¬ LPFeasible 9 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_9 lpCert8_9_valid
theorem lp_infeasible_d8_n10 : ¬ LPFeasible 10 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_10 lpCert8_10_valid
theorem lp_infeasible_d8_n11 : ¬ LPFeasible 11 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_11 lpCert8_11_valid
theorem lp_infeasible_d8_n12 : ¬ LPFeasible 12 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_12 lpCert8_12_valid
theorem lp_infeasible_d8_n13 : ¬ LPFeasible 13 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_13 lpCert8_13_valid
theorem lp_infeasible_d8_n14 : ¬ LPFeasible 14 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_14 lpCert8_14_valid
theorem lp_infeasible_d8_n15 : ¬ LPFeasible 15 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_15 lpCert8_15_valid
theorem lp_infeasible_d8_n16 : ¬ LPFeasible 16 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_16 lpCert8_16_valid
theorem lp_infeasible_d8_n17 : ¬ LPFeasible 17 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_17 lpCert8_17_valid
theorem lp_infeasible_d8_n18 : ¬ LPFeasible 18 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_18 lpCert8_18_valid
theorem lp_infeasible_d8_n19 : ¬ LPFeasible 19 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_19 lpCert8_19_valid
theorem lp_infeasible_d8_n20 : ¬ LPFeasible 20 8 2 :=
  checkLPFarkasCertFast_sound lpCert8_20 lpCert8_20_valid

end PIQEC.DualLP8A
