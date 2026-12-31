{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43Complement where

-- After restriction to W every primary class of X is represented
-- by a unique class from G. The construction is linear in both
-- degrees and works before imposing any equation on a pair.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
import Cubical.HITs.PropositionalTruncation as T

private module BinaryComplementProjection where
  -- Suppose X = G ⊕ I, and the kernel of h is a subspace that
  -- restricts isomorphically to I. Then G maps isomorphically to
  -- the image of h. The projection to G is given without choices.
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInIm; isInjective)
  open import BinaryFrames using (Two)
  open IsGroupHom

  module Along {G I X Y W : AbGroup ℓ-zero}
      (j : AbGroupHom G X) (p : AbGroupHom X G) (l : AbGroupHom I X) (r : AbGroupHom X I)
      (q : AbGroupHom Y X) (h : AbGroupHom X W) (s : AbGroupHom I Y)
      (two : Two I)
      (decompose : (x : fst X) → x ≡ AbGroupStr._+_ (snd X) (fst j (fst p x)) (fst l (fst r x)))
      (retract : (g : fst G) → fst p (fst j g) ≡ g)
      (cross : (g : fst G) → isInKer r (fst j g))
      (inverse : (i : fst I) → fst r (fst q (fst s i)) ≡ i)
      (faithful : (y : fst Y) → isInKer r (fst q y) → isInKer q y)
      (zero : (y : fst Y) → isInKer h (fst q y))
      (exact : (x : fst X) → isInKer h x → isInIm q x) where
    private
      module A = AbGroupStr (snd G)
      module B = AbGroupStr (snd I)
      module C = AbGroupStr (snd X)
      module D = AbGroupStr (snd W)
      correction = compGroupHom r (compGroupHom s q)
      clear = addGroupHom X X idGroupHom correction

    project : AbGroupHom X G
    project = compGroupHom clear p

    abstract
      reads : (x : fst X) → fst h (fst j (fst project x)) ≡ fst h x
      reads x = cong (fst h) (sym align) ∙ pres· (snd h) x (fst correction x)
        ∙ cong (fst h x D.+_) (zero (fst s (fst r x))) ∙ D.+IdR _
        where
        tail : fst r (fst clear x) ≡ B.0g
        tail = pres· (snd r) x (fst correction x)
          ∙ cong (fst r x B.+_) (inverse (fst r x)) ∙ two (fst r x)
        align : fst clear x ≡ fst j (fst project x)
        align = decompose (fst clear x) ∙ cong (fst j (fst project x) C.+_)
          (cong (fst l) tail ∙ pres1 (snd l)) ∙ C.+IdR _

      mono : isInjective (compGroupHom j h)
      mono g e = T.rec (A.is-set _ _) (λ { (y , eq) → sym (retract g)
        ∙ cong (fst p) (sym eq ∙ faithful y (cong (fst r) eq ∙ cross g)) ∙ pres1 (snd p) })
        (exact (fst j g) e)

private module StableCompositeKernel where
  -- Restriction to the fibre of a composite, when the first map
  -- induces an injection in the degree under consideration.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Nat.Order using (_≤_)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isInKer; isInIm)
  open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
  open import AdamsTerms using (H; module At)
  open import Cubical.Homotopy.Connected using (isConnected)
  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  open IsGroupHom

  import StableFiberPullback as Pull

  module Over (k : ℕ) {D X Y : Pointed₀} (p : D →∙ X) (q : X →∙ Y)
      (low : isConnected (2 + k) (typ D)) (high : isConnected (3 + k) (typ Y)) where
    f = q ∘∙ p
    module A = Pull.At k f low high ℤ/2 using (module Range; limit; p)
    W = fiber∙ f
    π : W →∙ X
    π = p ∘∙ A.p

    module AtDegree (n : ℕ) (bound : suc n ≤ A.limit)
        (mono : isInjective (coHomHom∙ {G = ℤ/2} n p)) where
      private
        module L = A.Range n bound using (from-target)
        module F = Exact.Functor ℤ/2 n using (compose)
      h = coHomHom∙ {G = ℤ/2} n π
      j = coHomHom∙ {G = ℤ/2} n q
      abstract
        vanishes : (y : fst (H Y n)) → isInKer h (fst j y)
        vanishes = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂
          (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} n)
            (funExt λ w → cong (fst g) (snd w) ∙ snd g))

        exact : (x : fst (H X n)) → isInKer h x → isInIm j x
        exact x e = T.map (λ { (v , t) → v , isInjective→isMono (coHomHom∙ n p) mono
          (F.compose p q v ∙ t) }) (L.from-target (coHomFun∙ n p x) (F.compose A.p p x ∙ e))

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isInKer)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import AdamsTerms using (H; module At)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom

open import ProbeR43Fibre using (module A)
open A using (W; π; to-X; f)
open import ProbeR43Letters using (q; letters; along)
open import ProbeCalibratedBasis using (Y)
open import ProbeComparisonProduct using (module Along; module Split)
open import ProbeComparisonEntries using (iG; ic)
open import TowerProbe using (G)
open import TowerProbeComparison using (X; g; module I) renaming (c to integral)
open import PointwiseProbeNull using (module P)
open import ChosenProbe using (c; reads)
open import ProbeR43Primary using (source)
import ProbeR43Splitting as S
private module Kernel = StableCompositeKernel using (module Over)
private module Complement = BinaryComplementProjection using (module Along)
import ProbePlusComparison
import TowerProbeBaseKernel
import ProbeComparisonRange as Range
import ProbeJointChoice

private
  module D = ProbePlusComparison.On (c , reads) using (module At; base; middle)
  module K₀ = TowerProbeBaseKernel.From (c , reads) using (mono53; mono54)
  module E₀ = Kernel.Over 40 to-X q (isConnectedSubtr 42 4 D.middle) ProbeJointChoice.connected
    using (module AtDegree)
  open P using (U⁺; project)

  module For (n : ℕ) (b : 2 + n ≤ 82) (t : suc n ≤ 82)
      (mono : isInjective (coHomHom∙ {G = ℤ/2} n project))
      (s : AbGroupHom (H I.Z n) (H Y n))
      (retract : (x : fst (H I.Z n)) → fst (along n) (fst s x) ≡ x)
      (faithful : (y : fst (H Y n)) → isInKer (along n) y → isInKer (letters n) y) where
    module A₀ = Split n b {G} {I.Z} Range.source Range.integral using (combine)
    module A₁ = Along n b {U⁺} {G} {I.Z} D.base Range.source Range.integral project using (mono)
    module E = E₀.AtDegree n t (A₁.mono mono) using (exact; vanishes)
    abstract
      left : (x : fst (H G n)) → coHomFun∙ n iG (coHomFun∙ n g x) ≡ x
      left = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} n) refl)
      off : (x : fst (H G n)) → coHomFun∙ n ic (coHomFun∙ n g x) ≡ 0ₕ∙ n
      off = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} n) (funExt λ _ → snd u))
    module C = Complement.Along (coHomHom∙ n g) (coHomHom∙ n iG)
      (coHomHom∙ n integral) (coHomHom∙ n ic) (letters n) (coHomHom∙ n π) s
      (At.red-two I.Z n) A₀.combine left off retract faithful E.vanishes E.exact
      using (mono; project; reads)
    module F = Exact.Functor ℤ/2 n using (compose)
    abstract
      exact : (x : fst (H X n)) → coHomFun∙ n source (fst C.project x) ≡ coHomFun∙ n π x
      exact x = sym (F.compose π g (fst C.project x)) ∙ C.reads x
      inject : isInjective (coHomHom∙ {G = ℤ/2} n source)
      inject x e = C.mono x (F.compose π g x ∙ e)

  module L = For 53 (27 , refl) (28 , refl)
    (D.At.inject 53 7 refl (28 , refl) K₀.mono53)
    S.Degree53.lift-back S.Degree53.retract S.Degree53.kernel using (module C; exact; inject)
  module R = For 54 (26 , refl) (27 , refl)
    (D.At.inject 54 6 refl (27 , refl) K₀.mono54)
    S.Degree54.lift-back S.Degree54.retract S.Degree54.kernel using (module C; exact; inject)

abstract
  first : AbGroupHom (H X 53) (H G 53)
  first = L.C.project
  second : AbGroupHom (H X 54) (H G 54)
  second = R.C.project

  agrees₁ : (x : fst (H X 53)) → coHomFun∙ 53 source (fst first x) ≡ coHomFun∙ 53 π x
  agrees₁ = L.exact
  agrees₂ : (y : fst (H X 54)) → coHomFun∙ 54 source (fst second y) ≡ coHomFun∙ 54 π y
  agrees₂ = R.exact
  mono₁ : isInjective (coHomHom∙ {G = ℤ/2} 53 source)
  mono₁ = L.inject
  mono₂ : isInjective (coHomHom∙ {G = ℤ/2} 54 source)
  mono₂ = R.inject
