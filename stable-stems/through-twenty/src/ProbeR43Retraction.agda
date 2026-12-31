{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43Retraction where

-- The three degree-60 relations give a retraction onto the kernel
-- of the comparison. Apply the general image section to select
-- boundary classes on Y constructively.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module RetractedKernelSection where
  -- A retraction onto the kernel chooses a preimage on the image.
  -- The construction works for arbitrary groups. No decision procedure,
  -- enumeration or commutativity assumption is needed.
  open import Cubical.Foundations.HLevels
  open import Cubical.Data.Sigma using (Σ≡Prop)
  open import Cubical.Algebra.Group.Base
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open IsGroupHom

  module Along {ℓ ℓ′} {G : Group ℓ} {H : Group ℓ′} (f : GroupHom G H) (r : GroupHom G G)
      (lands : (x : fst G) → isInKer f (fst r x))
      (fixes : (x : fst G) → isInKer f x → fst r x ≡ x) where
    private
      module A = GroupStr (snd G)
      module B = GroupStr (snd H)
      module U = GroupTheory G
    normalize : fst G → fst G
    normalize x = A.inv (fst r x) A.· x

    abstract
      preserves : (x : fst G) → fst f (normalize x) ≡ fst f x
      preserves x = pres· (snd f) (A.inv (fst r x)) x
        ∙ cong (B._· fst f x) (presinv (snd f) (fst r x)
          ∙ cong B.inv (lands x) ∙ GroupTheory.inv1g H) ∙ B.·IdL _

      unique : (x y : fst G) → fst f x ≡ fst f y → normalize x ≡ normalize y
      unique x y e = U.·CancelL (fst r x) (left x ∙ sym target)
        where
        left : (z : fst G) → fst r z A.· normalize z ≡ z
        left z = A.·Assoc _ _ _ ∙ cong (A._· z) (A.·InvR (fst r z)) ∙ A.·IdL _
        b : fst G
        b = x A.· A.inv y
        kernel : isInKer f b
        kernel = pres· (snd f) x (A.inv y) ∙ cong₂ B._·_ e (presinv (snd f) y) ∙ B.·InvR _
        factor : b A.· y ≡ x
        factor = sym (A.·Assoc _ _ _) ∙ cong (x A.·_) (A.·InvL y) ∙ A.·IdR _
        decompose : b A.· fst r y ≡ fst r x
        decompose = cong (A._· fst r y) (sym (fixes b kernel))
          ∙ sym (pres· (snd r) b y) ∙ cong (fst r) factor
        target : fst r x A.· normalize y ≡ x
        target = cong (A._· normalize y) (sym decompose)
          ∙ sym (A.·Assoc _ _ _) ∙ cong (b A.·_) (left y) ∙ factor

    module At (x : fst H) where
      Preimage = Σ[ y ∈ fst G ] fst f y ≡ x
      private
        select : Preimage → Preimage
        select (y , p) = normalize y , preserves y ∙ p
        abstract
          same : (u v : Preimage) → select u ≡ select v
          same (u , e) (v , d) = Σ≡Prop (λ _ → B.is-set _ _) (unique u v (e ∙ sym d))
      choose : isInIm f x → Preimage
      choose = T.rec→Set (isSetΣSndProp A.is-set (λ _ → B.is-set _ _)) select same

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInIm)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom

open import ProbeR43Fibre using (module A)
open A using (to-X; f)
open import ProbeR43Letters using (q)
open import ProbeCalibratedBasis using (Y; top; R; κ₁; κ₂; κ₃; module S; Basis)
open import TowerProbeComparison using (module I)
open import ChosenProbe using (c; reads; U; to-G)
open import ProbePairWitness using (b)
import ProbePlusComparison
import ProbeComparisonRange as Range
import ProbeCalibratedKernel as K₀
import ProbeBeforeSeven as Pre
import ProbeCalibratedSpace
import ProbeChosenIntegral
import ProbeR43Square
private
  module D = ProbePlusComparison.On (c , reads) using (reflect)
  module F = Exact.Functor ℤ/2 60 using (compose)

import TowerProbeEquations

open K₀ using (e₁; e₂; e₃)

map : AbGroupHom (H Y 60) (H A.D 60)
map = coHomHom∙ 60 f
correction : AbGroupHom (H Y 60) (H Y 60)
correction = addGroupHom (H Y 60) (H Y 60) (compGroupHom e₁ (S.line κ₁))
  (addGroupHom (H Y 60) (H Y 60) (compGroupHom e₂ (S.line κ₂)) (compGroupHom e₃ (S.line κ₃)))

private
  module Old = ProbeCalibratedSpace.Using.From ProbeChosenIntegral.chosen U to-G using (f; same; to-X)
  module B = AbGroupStr (snd (H A.D 60))

  abstract
    basis : Basis f e₁ e₂ e₃
    basis z p = T.rec (squash₂ _ _) (λ (t : Old.f ≡ Pre.From.f U to-G) →
      K₀.On.basis c reads z
        (cong (λ h → coHomFun∙ 60 h z) (sym t) ∙ sym (F.compose Old.to-X q z)
          ∙ D.reflect (coHomFun∙ 60 q z) (F.compose to-X q z ∙ p))) Old.same

    right : ProbeR43Square.Bridge → coHomFun∙ 55 f R ≡ 0ₕ∙ 55
    right h = cong ∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) (funExt λ d →
        cong snd (ProbeR43Square.square h (fst to-X d))
        ∙ cong (fst TowerProbeEquations.I.s) (cong fst (snd (fst (fst d)))) ∙ snd TowerProbeEquations.I.s))

    vanish : coHomFun∙ 55 f R ≡ 0ₕ∙ 55
    vanish = T.rec (squash₂ (coHomFun∙ 55 f R) (0ₕ∙ 55)) right ProbeR43Square.exists

    drop : coHomFun∙ 54 f top ≡ 0ₕ∙ 54
    drop = sym (Exact.Functor.compose ℤ/2 54 to-X q top)
      ∙ cong (coHomFun∙ 54 to-X) ProbeR43Letters.drop ∙ pres1 (snd (coHomHom∙ 54 to-X))

    over : (n i : ℕ) (u : fst (H Y n)) → coHomFun∙ n f u ≡ 0ₕ∙ n →
      coHomFun∙ (n + i) f (SqRed⁺ n i u) ≡ 0ₕ∙ (n + i)
    over n i u e = SqRed⁺-natural n i f u ∙ cong (SqRed⁺ n i) e ∙ pres1 (snd (SqRed⁺Hom n i))

    term : (u : fst (H Y 60)) → isInKer map u → (i : Bool) → isInKer map (S.scale u i)
    term u e false = pres1 (snd map)
    term u e true = e
    pair : (x y : fst (H Y 60)) → isInKer map x → isInKer map y → isInKer map (x +ₕ∙ y)
    pair x y h e = pres· (snd map) x y ∙ cong₂ B._+_ h e ∙ B.+IdL _

    lands : (z : fst (H Y 60)) → isInKer map (fst correction z)
    lands z = pair (S.scale κ₁ (fst e₁ z)) (S.scale κ₂ (fst e₂ z) +ₕ∙ S.scale κ₃ (fst e₃ z))
      (term κ₁ (over 54 6 top drop) (fst e₁ z))
      (pair (S.scale κ₂ (fst e₂ z)) (S.scale κ₃ (fst e₃ z))
        (term κ₂ (over 55 5 R vanish) (fst e₂ z))
        (term κ₃ (over 56 4 (SqRed⁺ 55 1 R) (over 55 1 R vanish)) (fst e₃ z)))

abstract
  choose : (z : fst (H A.D 60)) → isInIm map z → Σ[ u ∈ fst (H Y 60) ] fst map u ≡ z
  choose = RetractedKernelSection.Along.At.choose map correction lands basis
