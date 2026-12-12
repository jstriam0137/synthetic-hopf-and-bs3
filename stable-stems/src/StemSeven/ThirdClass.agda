{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ThirdClass where

-- The same class marks the lower nine-torsion subgroup, survives
-- the six suspensions, and marks the stable nine-torsion subgroup
-- whenever the corresponding size bound is available.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary.Base using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.FromThree using (S)
open import StemSeven.Projection using (G)
open import StemSeven.SixKernel using (E)
open import StemSeven.SixOdd using (module Low; module High)
open import StemSeven.Stable using (K; bridge)
open import StemSeven.StableTorsion using (module Stable)
open import StemSeven.LocalTests using (Class₃)
open import StemSeven.SpanSpectrum using (send)
import StemSeven.ThirdChart as Chart

private
  module H = GroupStr (snd S)
  module J = GroupStr (snd G)
  module U = GroupStr (snd K)
  open IsGroupHom
  abstract
    nine : (A : Group₀) (x : fst A) → pos 3 ℤ[ A ]· x ≡ GroupStr.1g (snd A) →
      pos 9 ℤ[ A ]· x ≡ GroupStr.1g (snd A)
    nine A x p = multiply A x 3 3 ∙ cong (pos 3 ℤ[ A ]·_) p ∙ rUnitℤ· A (pos 3)

Kernel = (x : fst S) → isInKer E x → pos 2 ℤ[ S ]· x ≡ H.1g

module On (a : fst S) (p : pos 3 ℤ[ S ]· a ≡ H.1g) (nz : ¬ a ≡ H.1g) where
  period : pos 9 ℤ[ S ]· a ≡ H.1g
  period = nine S a p

  private
    module A = Chart.On.Inside S a p nz (Low.scale 9) period

  low : Bound 3 (fst (Low.group 9)) → GroupEquiv (ℤGroup/ 3) (Low.group 9)
  low = A.chart

  low-one : (b : Bound 3 (fst (Low.group 9))) → fst (fst (fst (low b)) (1 , tt)) ≡ a
  low-one = A.at-one

  low-marked : (b : Bound 3 (fst (Low.group 9))) → fst (fst (low b)) (1 , tt) ≡ (a , period)
  low-marked = A.marked

  abstract
    survives : Kernel → ¬ fst E a ≡ J.1g
    survives ker q = nz (sym (H.·IdR a) ∙ cong (a H.·_) (sym (ker a q)) ∙ p)

    high-period : pos 3 ℤ[ G ]· fst E a ≡ J.1g
    high-period = sym (homPresℤ· E a (pos 3)) ∙ cong (fst E) p ∙ pres1 (snd E)

    stable-nonzero : Kernel → ¬ fst send a ≡ U.1g
    stable-nonzero ker q = survives ker (sym (retEq (fst bridge) (fst E a))
      ∙ cong (invEq (fst bridge)) (q ∙ sym (pres1 (snd bridge))) ∙ retEq (fst bridge) _)

    stable-period : pos 3 ℤ[ K ]· fst send a ≡ U.1g
    stable-period = sym (homPresℤ· send a (pos 3)) ∙ cong (fst send) p ∙ pres1 (snd send)

  stable : Kernel → Class₃
  stable ker = fst send a , stable-period , stable-nonzero ker

  module Charts (ker : Kernel) where
    private
      module B = Chart.On.Inside G (fst E a) high-period (survives ker)
        (High.scale 9) (nine G (fst E a) high-period)
      module C = Chart.On.Inside K (fst send a) stable-period (stable-nonzero ker)
        (Stable.scale 9) (nine K (fst send a) stable-period)

    high : Bound 3 (fst (High.group 9)) → GroupEquiv (ℤGroup/ 3) (High.group 9)
    high = B.chart
    high-one : (b : Bound 3 (fst (High.group 9))) → fst (fst (fst (high b)) (1 , tt)) ≡ fst E a
    high-one = B.at-one

    spectrum : Bound 3 (fst (Stable.group 9)) → GroupEquiv (ℤGroup/ 3) (Stable.group 9)
    spectrum = C.chart
    spectrum-one : (b : Bound 3 (fst (Stable.group 9))) →
      fst (fst (fst (spectrum b)) (1 , tt)) ≡ fst send a
    spectrum-one = C.at-one
