{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43HighChange where

-- On the degree-51 factor, changing the comparison can leave at
-- most Sq⁷ Sq². We also obtain a measurement of the comparison
-- with that representative, including when its coefficient is zero.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; _+ₕ∙_)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import PointwiseAdem using (E; add)
open import EMTrackTest using (module F)
open import AdamsTerms using (H)

private module EMTrackBasis where
  -- If a square is invisible on differences, a selected evaluation
  -- on a basis determines a measurement for every representative.
  import R43FoldClasses as Classes
  open IsGroupHom
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-zero)
  open import SuspendedProjectiveClass using (K)
  import EMTrackSquares
  import EMTrackReindex
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺-additive)
  open import R43Fold using (scale)
  import MarkedRepresentative

  module On (k i : ℕ) (X : Pointed₀) (ψ : AbGroupHom (H X (suc (k + i))) Scalars)
      (axis : typ X → E (2 + (k + i))) where
    module A = EMTrackSquares.On k i X
    module S = A.Along ψ using (module L; module R; pull; transfer)
    module N = Classes.On.In X (suc k) using (class; plus)
    n = 2 + k
    m = 2 + (k + i)
    term : Bool → A.B.U
    term b x = scale m (axis x) b
    Data : fst (H X n) → Type
    Data t = Σ[ f ∈ A.A.U ] (N.class f ≡ t) × (Σ[ b ∈ Bool ] A.B.D.On.Track X (A.map f) (term b))
    abstract
      base : Data (0ₕ∙ n)
      base = (λ _ → 0ₖ n) , Classes.D.pointed (suc k) X (const∙ _ _) , false , λ _ → Sq⁺-zero n i

      sum : (x y : fst (H X n)) → Data x → Data y → Data (x +ₕ∙ y)
      sum x y (f , p , b , h) (g , q , c , l) =
        A.A.plus f g , (N.plus f g ∙ cong₂ _+ₕ∙_ p q) , b F.+ c , λ w →
          Sq⁺-additive n i (f w) (g w) ∙ cong₂ (add m) (h w) (l w)
            ∙ MarkedRepresentative.split m (axis w) b c

      give : (f : X →∙ K n) (b : Bool) →
        ((x : typ X) → Sq⁺ n i (fst f x) ≡ scale m (axis x) b) → Data ∣ f ∣₂
      give f b h = fst f , Classes.D.pointed (suc k) X f , b , h

      mark : ((x : fst (H X (suc k))) → fst S.pull x ≡ false) →
        ((x : fst (H X n)) → Data x) → (f : A.A.U) → Σ[ b ∈ Bool ] S.R.Mark (A.map f) (term b)
      mark vanish select f = let g , p , b , h = select (N.class f)
        in b , S.R.connect (S.transfer (S.L.silent vanish (EMTrackReindex.On.compare k X f g (sym p))))
          (S.R.fixed h)

open IsGroupHom
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-zero)
open import SuspendedProjectiveClass using (K)
open import Cubical.Data.Bool using (true)

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import PointwiseAdemNormalForm using (adem)
open import Cubical.Data.Unit using (tt)
import TowerProbeSecond as S

import R43HighData as Data

axis : E 51 → E 60
axis x = Sq⁺ 53 7 (Sq⁺ 51 2 x)
module C = EMTrackBasis.On 55 3 (K 51) S.χv′ axis

private
  χ = C.S.pull
  abstract
    sq-3-6-51 : (x : E 51) → Sq⁺ 57 3 (Sq⁺ 51 6 x) ≡ 0ₖ 60
    sq-3-6-51 = adem 51 3 6 tt

    sq-3-5-52 : (x : E 52) → Sq⁺ 57 3 (Sq⁺ 52 5 x) ≡ Sq⁺ 53 7 (Sq⁺ 52 1 x)
    sq-3-5-52 = adem 52 3 5 tt

    sq-3-4-53 : (x : E 53) → Sq⁺ 57 3 (Sq⁺ 53 4 x) ≡ Sq⁺ 53 7 x
    sq-3-4-53 = adem 53 3 4 tt

    sq-1-1-51 : (x : E 51) → Sq⁺ 52 1 (Sq⁺ 51 1 x) ≡ 0ₖ 53
    sq-1-1-51 = adem 51 1 1 tt

    sq-3-4-52 : (x : E 52) → Sq⁺ 56 3 (Sq⁺ 52 4 x) ≡ Sq⁺ 52 7 x
    sq-3-4-52 = adem 52 3 4 tt

    sq-3-5-51 : (x : E 51) → Sq⁺ 56 3 (Sq⁺ 51 5 x) ≡ Sq⁺ 52 7 (Sq⁺ 51 1 x)
    sq-3-5-51 = adem 51 3 5 tt

    zero : (f : K 51 →∙ K 56) →
      ((x : E 51) → Sq⁺ 56 3 (fst f x) ≡ Sq⁺ 52 7 (Sq⁺ 51 1 x)) →
      fst χ ∣ f ∣₂ ≡ false
    zero f p = cong (fst S.χv′) (cong ∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) (funExt p))) ∙ S.read71

    silent : (x : fst (H (K 51) 56)) → fst χ x ≡ false
    silent = Data.Degree56From51.For.induce (λ x → fst χ x ≡ false)
      (pres1 (snd χ)) (λ x y a b → pres· (snd χ) x y ∙ cong₂ F._+_ a b)
      (zero (Sq⁺∙ 52 4 ∘∙ (Sq⁺∙ 51 1 ∘∙ idfun∙ _)) (λ x → sq-3-4-52 (Sq⁺ 51 1 x)))
      (zero (Sq⁺∙ 51 5 ∘∙ idfun∙ _) sq-3-5-51)

    select : (x : fst (H (K 51) 57)) → C.Data x
    select = Data.Degree57From51.For.induce C.Data C.base C.sum
      (C.give (Sq⁺∙ 53 4 ∘∙ (Sq⁺∙ 51 2 ∘∙ idfun∙ _)) true (λ x → sq-3-4-53 (Sq⁺ 51 2 x)))
      (C.give (Sq⁺∙ 52 5 ∘∙ (Sq⁺∙ 51 1 ∘∙ idfun∙ _)) false
        (λ x → sq-3-5-52 (Sq⁺ 51 1 x) ∙ cong (Sq⁺ 53 7) (sq-1-1-51 x) ∙ Sq⁺-zero 53 7))
      (C.give (Sq⁺∙ 51 6 ∘∙ idfun∙ _) false sq-3-6-51)

abstract
  calibrate : (f : E 51 → E 57) → Σ[ b ∈ Bool ] C.S.R.Mark (λ x → Sq⁺ 57 3 (f x)) (C.term b)
  calibrate = C.mark silent select
