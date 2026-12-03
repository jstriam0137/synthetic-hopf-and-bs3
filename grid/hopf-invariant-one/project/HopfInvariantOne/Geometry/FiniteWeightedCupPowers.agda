{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteWeightedCupPowers where

-- Homogeneous tensor coordinates for the actual cohomology of all finite
-- powers, assuming only coordinates for the indicated single space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ∸-≤)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv; makeIsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; coHomEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit using (H⁰[Unit,G]≅G; Hⁿ⁺¹[Unit,G]≅0)
import HopfInvariantOne.Algebra.FiniteWeightRows as Rows
import HopfInvariantOne.Geometry.FiniteWeightedCupColumns as Columns
import HopfInvariantOne.Geometry.FiniteExternalCupPowers as Powers

module At (Y M : Type₀) (finite : isFinOrd M) (weight : M → ℕ) (rep : (m : M) → Y → EM ℤ/2 (weight m)) where
  module C = Columns.At Y M finite weight rep using (Basis; module From)
  module P = Powers.At Y using (Power; power-step)
  module R = Rows.At M finite weight using (Row; total; empty-row; no-row; module Step)
  G : ℕ → ℕ → AbGroup ℓ-zero
  G s t = coHomGr t ℤ/2 (P.Power s)
  V : ℕ → ℕ → AbGroup ℓ-zero
  V s t = ΠAbGroup {X = R.Row s t} (λ _ → ℤ/2)
  private
    base : Iso Unit (P.Power 0)
    Iso.fun base tt ()
    Iso.inv base _ = tt
    Iso.sec base f = funExt λ ()
    Iso.ret base tt = refl
    scalar : AbGroupEquiv ℤ/2 (V 0 0)
    scalar .fst = isoToEquiv (iso (λ x _ → x) (λ f → f (R.empty-row .fst)) (λ f → funExt λ j → cong f (R.empty-row .snd j)) (λ _ → refl))
    scalar .snd = makeIsGroupHom λ _ _ → refl
    zero-coords : (t : ℕ) → AbGroupEquiv (trivialAbGroup {ℓ = ℓ-zero}) (V 0 (suc t))
    zero-coords t .fst = isoToEquiv (iso (λ _ r → Empty.rec (R.no-row t r)) (λ _ → lift tt) (λ f → funExt λ r → Empty.rec (R.no-row t r)) (λ _ → refl))
    zero-coords t .snd = makeIsGroupHom λ _ _ → funExt λ r → Empty.rec (R.no-row t r)
  base-chart : (t : ℕ) → AbGroupEquiv (G 0 t) (V 0 t)
  base-chart zero = compGroupEquiv (coHomEquiv zero base) (compGroupEquiv H⁰[Unit,G]≅G scalar)
  base-chart (suc t) = compGroupEquiv (coHomEquiv (suc t) base) (compGroupEquiv (Hⁿ⁺¹[Unit,G]≅0 t) (zero-coords t))
  module From (D : ℕ) (data₀ : C.Basis D) where
    module Step (s t : ℕ) (le : t ≤ D) where
      module E = C.From D data₀ t le using (columns; verified; module C)
      module Col = Powers.Columns E.columns using (module Over)
      module L = R.Step s t using (drop; split; Tail; prepend)
      module J = E.C using (count; left; right; degree; mask)
      left-bound : (i : F.Fin J.count) → J.left i ≤ D
      left-bound i = ≤-trans (∸-≤ t (J.right i)) le
      build : ((i : F.Fin J.count) → AbGroupEquiv (G s (J.left i)) (V s (J.left i))) → AbGroupEquiv (G (suc s) t) (V (suc s) t)
      build previous = compGroupEquiv (invGroupEquiv (coHomEquiv t (P.power-step s)))
        (compGroupEquiv (invGroupEquiv (Col.Over.comparison (P.Power s) E.verified)) (compGroupEquiv factors uncurry))
        where
        factors : AbGroupEquiv (ΠAbGroup (λ i → G s (J.left i))) (ΠAbGroup (λ i → V s (J.left i)))
        factors .fst = equivΠCod (λ i → previous i .fst)
        factors .snd = makeIsGroupHom λ x y → funExt λ i → IsGroupHom.pres· (previous i .snd) (x i) (y i)
        uncurry : AbGroupEquiv (ΠAbGroup (λ i → V s (J.left i))) (V (suc s) t)
        uncurry .fst = isoToEquiv (iso
          (λ f j → f (L.drop j .fst) (L.drop j .snd))
          (λ f i r → f (invEq L.split (i , r)))
          (λ f → funExt λ j → cong f (retEq L.split j))
          (λ f → funExt λ i → funExt λ r → cong (λ j → f (j .fst) (j .snd)) (secEq L.split (i , r))))
        uncurry .snd = makeIsGroupHom λ _ _ → refl
    chart : (s t : ℕ) (le : t ≤ D) → AbGroupEquiv (G s t) (V s t)
    chart zero t le = base-chart t
    chart (suc s) t le = Step.build s t le (λ i → chart s (Step.J.left s t le i) (Step.left-bound s t le i))
