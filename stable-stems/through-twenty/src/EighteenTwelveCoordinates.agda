{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTwelveCoordinates where

-- Assemble four cyclic axes by testing only their central
-- involutions. The two middle tests are independent at the
-- previous level, and the final one is a stable η product.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≃-×)
open import Cubical.Data.Fin using (Fin; factorEquiv)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound)
open import ThreeByThree using (send; Period)
open import PeriodCharts using (both; period)
open import ChosenCharts using (C; _⊕_)
open import DetectedDyadicAxis using (module Axis; module Full; Faithful)
open IsGroupHom

Model = C 2 ⊕ C 4 ⊕ C 4 ⊕ C 32
private
  e : Fin 1024 ≃ fst Model
  e = compEquiv (invEquiv (factorEquiv {2} {512})) (≃-× (idEquiv _)
    (compEquiv (invEquiv (factorEquiv {4} {128})) (≃-× (idEquiv _)
      (invEquiv (factorEquiv {4} {32})))))

  abstract
    exponent : (x : fst Model) → Period 32 Model x
    exponent = both {C 2} {C 4 ⊕ C 4 ⊕ C 32} 32 (period 1 16)
      (both {C 4} {C 4 ⊕ C 32} 32 (period 3 8)
        (both {C 4} {C 32} 32 (period 3 8) (period 31 1)))

module At {G B Z : Group₀} (c : Comm G) (E : GroupHom G B)
    (p q : GroupHom B Z) (r : GroupHom B (C 2))
    (x u v w : fst G) (tx : Period 32 G x) (tu : Period 4 G u)
    (tv : Period 4 G v) (tw : Period 2 G w)
    (long : ¬ Period 16 G x) (vanish : isInKer E (pos 16 ℤ[ G ]· x))
    (first : ¬ isInKer p (fst E (pos 2 ℤ[ G ]· u)))
    (second : ¬ isInKer q (fst E (pos 2 ℤ[ G ]· v)))
    (off : isInKer q (fst E (pos 2 ℤ[ G ]· u)))
    (last : ¬ isInKer r (fst E w)) where
  private
    module X = Axis 16 30 refl {G} x tx
    module U = Axis.Add 2 2 refl {G} u tu c X.f
    module V = Axis.Add 2 2 refl {G} v tv c U.sum
    module W = Axis.Add 1 0 refl {G} w tw c V.sum
    a = compGroupHom E p
    b = compGroupHom E q
    d = compGroupHom E r

    abstract
      first-step : Faithful U.sum
      first-step = U.detect a first
        (X.invisible a (cong (fst p) vanish ∙ pres1 (snd p))) (X.base long)

      next-step : Faithful V.sum
      next-step = V.detect b second
        (U.vanishes b off (X.invisible b (cong (fst q) vanish ∙ pres1 (snd q)))) first-step

      killed : (y : fst G) → isInKer d (pos 2 ℤ[ G ]· y)
      killed y = homPresℤ· d y (pos 2) ∙ period 1 1 _

      final : Faithful W.sum
      final = W.detect d (λ t → last (cong (fst d) (sym (GroupStr.·IdR (snd G) w)) ∙ t))
        (V.vanishes d (killed v) (U.vanishes d (killed u)
          (X.invisible d (cong (fst r) vanish ∙ pres1 (snd r))))) next-step

  chart : Bound 1024 (fst (Torsion.group G c 32)) → GroupEquiv Model (Torsion.group G c 32)
  chart bound = Full.chart c 5 1024 e exponent W.sum final bound
