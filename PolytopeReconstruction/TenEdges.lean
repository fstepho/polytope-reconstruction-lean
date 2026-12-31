module

public import PolytopeReconstruction.TenData
public import PolytopeReconstruction.Diagonals

/-! Integer normals for all ten vertices and all 39 edges on each side.
The exclusions follow by restriction to the original nine points. -/
@[expose] public section

namespace PolytopeReconstruction
open Matrix

private def normal (q : Bool) (i j : W) : Fin 5 → ℤ :=
  match q, min i.val j.val, max i.val j.val with
  | false, 0, 0 => ![1697,1307,-137,1762,-1006]
  | false, 0, 1 => ![219,917,-9,808,-77]
  | false, 0, 2 => ![1558,350,-32,658,-889]
  | false, 0, 3 => ![-48,242,108,218,63]
  | false, 0, 4 => ![154,389,166,815,-75]
  | false, 0, 5 => ![1729,753,-181,652,-924]
  | false, 0, 7 => ![1741,802,-385,1347,-1125]
  | false, 0, 8 => ![139,957,-105,1104,-117]
  | false, 0, 9 => ![1591,1062,-463,1747,-1139]
  | false, 1, 1 => ![424,1328,500,604,39]
  | false, 1, 2 => ![56,193,736,-505,319]
  | false, 1, 3 => ![-49,909,393,582,123]
  | false, 1, 4 => ![-49,236,449,-143,238]
  | false, 1, 5 => ![351,351,-32,161,-152]
  | false, 1, 6 => ![-13,62,341,-259,170]
  | false, 1, 8 => ![172,1347,124,1073,-66]
  | false, 1, 9 => ![260,430,-199,449,-217]
  | false, 2, 2 => ![912,353,238,408,-468]
  | false, 2, 3 => ![96,484,214,662,-159]
  | false, 2, 4 => ![210,202,652,210,91]
  | false, 2, 5 => ![1978,295,308,-225,-864]
  | false, 2, 6 => ![99,90,285,163,15]
  | false, 2, 7 => ![1806,403,-204,879,-1174]
  | false, 2, 9 => ![1648,657,-354,1545,-1276]
  | false, 3, 3 => ![201,1202,233,1371,-243]
  | false, 3, 4 => ![-338,735,506,777,259]
  | false, 3, 5 => ![527,390,-247,419,-458]
  | false, 3, 7 => ![509,388,-285,529,-488]
  | false, 3, 8 => ![-123,1042,283,1217,2]
  | false, 3, 9 => ![485,646,-319,1155,-583]
  | false, 4, 4 => ![94,618,788,738,177]
  | false, 4, 5 => ![368,-187,454,-713,126]
  | false, 4, 6 => ![45,50,140,97,11]
  | false, 4, 8 => ![-350,733,438,927,219]
  | false, 4, 9 => ![12,245,-218,1227,-292]
  | false, 5, 5 => ![2430,1055,-108,595,-1263]
  | false, 5, 6 => ![352,-191,430,-693,116]
  | false, 5, 7 => ![2182,1109,-460,1085,-1361]
  | false, 5, 9 => ![1030,623,-281,658,-693]
  | false, 6, 6 => ![186,207,522,497,-3]
  | false, 6, 7 => ![246,-22,-100,574,-255]
  | false, 6, 8 => ![-240,351,216,679,53]
  | false, 6, 9 => ![16,91,-134,609,-168]
  | false, 7, 7 => ![2250,1190,-670,1876,-1613]
  | false, 7, 8 => ![225,397,-252,553,-243]
  | false, 7, 9 => ![2072,1293,-780,2093,-1610]
  | false, 8, 8 => ![116,1555,-12,1913,-234]
  | false, 8, 9 => ![404,1023,-548,1717,-574]
  | false, 9, 9 => ![1042,784,-403,1359,-861]
  | true, 0, 0 => ![-38,-765,-1940,1683,-908]
  | true, 0, 1 => ![-664,375,-708,869,119]
  | true, 0, 2 => ![685,-1232,-1161,497,-994]
  | true, 0, 3 => ![-216,74,-144,218,63]
  | true, 0, 4 => ![-174,-203,-548,701,-180]
  | true, 0, 5 => ![334,-969,-1610,923,-931]
  | true, 0, 7 => ![97,-223,-408,310,-255]
  | true, 0, 8 => ![-687,467,-745,1158,79]
  | true, 0, 9 => ![110,-493,-1536,1467,-838]
  | true, 1, 1 => ![-1384,-29,-710,299,446]
  | true, 1, 2 => ![-50,-51,26,-83,31]
  | true, 1, 3 => ![-461,15,-165,108,167]
  | true, 1, 4 => ![-449,-236,49,-333,238]
  | true, 1, 5 => ![-338,38,-346,208,55]
  | true, 1, 6 => ![-534,-537,290,-893,341]
  | true, 1, 8 => ![-1164,312,-774,782,313]
  | true, 1, 9 => ![-122,111,-202,242,-7]
  | true, 2, 2 => ![199,-1777,-1251,492,-1061]
  | true, 2, 3 => ![-312,-225,-178,471,-186]
  | true, 2, 4 => ![-381,-793,-107,-84,-77]
  | true, 2, 5 => ![580,-1767,-1304,-45,-1059]
  | true, 2, 6 => ![-355,-691,-75,30,-88]
  | true, 2, 7 => ![805,-1346,-1413,709,-1250]
  | true, 2, 9 => ![551,-856,-1321,1433,-1199]
  | true, 3, 3 => ![-457,40,-377,625,-37]
  | true, 3, 4 => ![-419,16,-73,315,105]
  | true, 3, 5 => ![-55,-30,-303,233,-127]
  | true, 3, 7 => ![-22,11,-280,281,-142]
  | true, 3, 8 => ![-243,74,-109,281,41]
  | true, 3, 9 => ![-194,233,-760,1435,-422]
  | true, 4, 4 => ![-786,-613,-366,477,23]
  | true, 4, 5 => ![-28,-757,-200,-505,-91]
  | true, 4, 6 => ![-368,-661,-78,113,-82]
  | true, 4, 8 => ![-787,146,-109,813,184]
  | true, 4, 9 => ![-86,219,-248,1171,-250]
  | true, 5, 5 => ![86,-1349,-2094,885,-1073]
  | true, 5, 6 => ![24,-681,-124,-515,-79]
  | true, 5, 7 => ![314,-955,-2100,1347,-1178]
  | true, 5, 9 => ![52,-322,-976,707,-504]
  | true, 6, 6 => ![-360,-633,-94,213,-114]
  | true, 6, 7 => ![57,-69,-76,104,-81]
  | true, 6, 8 => ![-411,49,87,556,33]
  | true, 6, 9 => ![-4,44,-28,189,-42]
  | true, 7, 7 => ![172,-435,-1096,901,-652]
  | true, 7, 8 => ![-453,504,-795,1193,-86]
  | true, 7, 9 => ![146,-509,-1980,1841,-1106]
  | true, 8, 8 => ![-1263,615,-927,1874,124]
  | true, 8, 9 => ![-583,744,-955,2053,-217]
  | true, 9, 9 => ![2,-160,-1100,1359,-630]
  | _, _, _ => 0

private def value (q : Bool) (i j k : W) : ℤ :=
  eval10 (normal q i j) q k

set_option maxHeartbeats 6000000 in
private theorem cert : ∀ (q : Bool) (i j : W), allowed10 i j →
    value q i j i = value q i j j ∧
      ∀ k, k ≠ i → k ≠ j → value q i j k < value q i j i := by
  decide +kernel

private theorem expose (q : Bool) (i j : W) (h : allowed10 i j) : exposed10 q i j := by
  refine ⟨fun t => (normal q i j t : ℝ), ?_, fun k hi hj => ?_⟩
  all_goals simp only [← cast_eval10, Int.cast_inj, Int.cast_lt]
  · exact (cert q i j h).1
  · exact (cert q i j h).2 k hi hj

private theorem restrict (q : Bool) (i j : V) :
    exposed10 q i.castSucc j.castSucc → exposed q i j := by
  rintro ⟨c, he, hl⟩
  refine ⟨c, ?_, fun k hi hj => ?_⟩
  · simpa only [p10_castSucc] using he
  · simpa only [p10_castSucc] using hl k.castSucc
      ((Fin.castSucc_injective _).ne hi) ((Fin.castSucc_injective _).ne hj)

theorem exposed10_iff (q : Bool) (i j : W) : exposed10 q i j ↔ allowed10 i j := by
  refine ⟨fun h => ?_, expose q i j⟩
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
  case inr => exact Or.inl rfl
  rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
  · exact Or.inr (Or.inr (only_allowed q i j (restrict q i j h)))
  · exact Or.inr (Or.inl rfl)

end PolytopeReconstruction
