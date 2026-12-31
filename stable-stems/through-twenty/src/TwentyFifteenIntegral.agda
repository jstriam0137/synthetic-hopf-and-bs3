{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyFifteenIntegral where

-- The lower estimate on S¹⁵ exhausts the stable binary part.
-- The Hopf calculation on S¹⁸ lets all doubles desuspend to S¹⁷,
-- hence stabilization is an equivalence even integrally.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module CorrectionExact where
  -- For a surjection p, lift a class x and cancel its obstruction
  -- H in the kernel of p. Exactness then gives a lift through E.
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open IsGroupHom

  module At {A B C D : Group₀} (E : GroupHom A B) (H : GroupHom B C)
    (p : GroupHom B D) (exact : (x : fst B) → isInKer H x → isInIm E x) where
    private
      module V = GroupStr (snd B)
      module W = GroupStr (snd C)
      module U = GroupStr (snd D)
    abstract
      lift-through : (x : fst D) (v : fst B) → fst p v ≡ x →
        T.∥ Σ[ u ∈ fst B ] isInKer p u × (fst H u ≡ fst H v) ∥₁ →
        isInIm (compGroupHom E p) x
      lift-through x v t = T.rec T.squash₁ (λ { (u , z , r) → T.map
        (λ { (a , q) → a , cong (fst p) q ∙ pres· (snd p) v (V.inv u)
          ∙ cong₂ U._·_ t (presinv (snd p) u ∙ cong U.inv z)
          ∙ cong (x U.·_) (sym (U.·IdR _) ∙ U.·InvL _) ∙ U.·IdR _ })
        (exact (v V.· V.inv u) (pres· (snd H) v (V.inv u)
          ∙ cong₂ W._·_ (sym r) (presinv (snd H) u) ∙ W.·InvR _)) })

private module SaturatedInjection where
  -- A monomorphism which attains the upper bound for the binary part
  -- covers that entire part. At exponent 24 it therefore suffices to
  -- know that the image contains all doubles.
  open import Cubical.Data.Nat using (ℕ; _^_)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.Sigma using (Σ≡Prop)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import StemThree.BoundExhaustion using (exhausts)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import FiniteKernelLift using (Family)
  open import BinaryAscent using (Lower)
  open import BinaryBounds using (Upper)
  open import BinarySaturation using (Part; module At)
  open import DyadicScale using (doubles)
  open IsGroupHom

  module Along {G H : Group₀} (c : Comm G) (d : Comm H) (f : GroupHom G H)
    (mono : isInjective f) (n : ℕ) (lower : Lower {G} n c) (upper : Upper {H} n d) where
    private
      module A = GroupStr (snd G)
      module B = GroupStr (snd H)

      module Given (r : ℕ) (a : Family n (fst (Torsion.group G c (2 ^ r)))) where
        value : Fin n → Part H
        value i = fst f (fst (fst a i)) , T.∣ r , doubles H r _ ∙ send {n = 2 ^ r} f _ (snd (fst a i)) ∣₁

        abstract
          covers : (x : Part H) → isInIm f (fst x)
          covers x = T.map (λ { (i , t) → fst (fst a i) , cong fst t })
            (exhausts (At.bound d n upper) value (λ {i} {j} q →
              snd a (Σ≡Prop (λ _ → A.is-set _ _) (isInjective→isMono f mono (cong fst q)))) x)

    abstract
      binary : (x : Part H) → isInIm f (fst x)
      binary x = T.rec T.squash₁ (λ { (r , a) → Given.covers r a x }) lower

      full : ((y : fst H) → Period 24 H y) →
        ((y : fst H) → isInIm f (pos 2 ℤ[ H ]· y)) → isSurjective f
      full order even y = T.map2 (λ { (a , p) (b , q) → a A.· A.inv b ,
        pres· (snd f) a (A.inv b) ∙ cong₂ B._·_ p (presinv (snd f) b ∙ cong B.inv q)
          ∙ sym (B.·Assoc y _ _) ∙ cong (y B.·_) (B.·InvR _) ∙ B.·IdR y })
        (binary (pos 3 ℤ[ H ]· y , T.∣ 3 , doubles H 3 _ ∙ sym (multiply H y 8 3) ∙ order y ∣₁))
        (even y)

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ChosenCharts using (C)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import BinaryDescent using (from-primary)
open import TwentyStableImage
open import TwentyUpperParity using (from-eighteen; stable; onward)
open import TwentyRimDouble using (E₁₇; H₁₈; module J)
open import TwentyRimColumn using (correct; module Boundary)
import TwentyMiddleSizes
import TwentyLowerAscent
import TwentyBinary
import TwentyIntegral

open IsGroupHom

private module Sizes = TwentyMiddleSizes.From TwentyLowerAscent.seven

private
  module D = CorrectionExact.At E₁₇ H₁₈ from-eighteen J.exact
  module B = GroupStr (snd (A 22))

  abstract
    exponent : (x : fst (A 22)) → Period 24 (A 22) x
    exponent x = T.rec (B.is-set _ _) (λ e → Chart.period 23 (A 22) e x)
      (TwentyIntegral.merely-cyclic 0)

    even : (x : fst (A 22)) → isInIm stable₁₇ (pos 2 ℤ[ A 22 ]· x)
    even x = T.rec T.squash₁ (λ { (v , q) →
      let u = pos 2 ℤ[ A 18 ]· v in
      D.lift-through _ u (homPresℤ· from-eighteen v (pos 2) ∙ cong (pos 2 ℤ[ A 22 ]·_) q)
        (T.map (λ { (w , t , h) → w , (cong (fst stable) t ∙ pres1 (snd stable)) ,
          h ∙ sym (homPresℤ· H₁₈ v (pos 2)) })
          (correct (pos 2 ℤ[ J.Z ]· fst H₁₈ v) (sym (multiply J.Z (fst H₁₈ v) 12 2)
            ∙ Boundary.C.period _))) }) (onward x)

    mono₁₅ : isInjective stable₁₅
    mono₁₅ x q = fifteen-mono x (sixteen-mono (fst E₁₅ x) (mono _ q))

    doubles : (x : fst (A 22)) → isInIm stable₁₅ (pos 2 ℤ[ A 22 ]· x)
    doubles x = T.rec T.squash₁ (λ { (v , q) → T.rec T.squash₁
      (λ { (u , t) → T.map (λ { (z , s) → z , cong (fst stable₁₆) s
        ∙ cong (fst stable₁₇) t ∙ q }) (fifteen-onto u) }) (sixteen-onto v) }) (even x)

  module M = SaturatedInjection.Along (c 15) (c 22) stable₁₅ mono₁₅ 8 Sizes.fifteen-low
    (from-primary (A 22) (c 22) 8 (TwentyBinary.upper 0))

abstract
  onto₁₅ : isSurjective stable₁₅
  onto₁₅ = M.full exponent doubles

  onto₁₆ : isSurjective stable₁₆
  onto₁₆ x = T.map (λ { (v , t) → fst E₁₅ v , t }) (onto₁₅ x)

  onto₁₇ : isSurjective stable₁₇
  onto₁₇ x = T.map (λ { (v , t) → fst E₁₆ v , t }) (onto₁₆ x)

fifteen-equiv : GroupEquiv (A 15) (A 22)
fifteen-equiv = BijectionIsoToGroupEquiv (bijIso stable₁₅ mono₁₅ onto₁₅)

sixteen-equiv : GroupEquiv (A 16) (A 22)
sixteen-equiv = BijectionIsoToGroupEquiv (bijIso stable₁₆
  (λ x q → sixteen-mono x (mono _ q)) onto₁₆)

seventeen-equiv : GroupEquiv (A 17) (A 22)
seventeen-equiv = BijectionIsoToGroupEquiv (bijIso stable₁₇ mono onto₁₇)
