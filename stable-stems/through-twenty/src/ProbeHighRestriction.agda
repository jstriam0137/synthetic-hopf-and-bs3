{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeHighRestriction where

-- The fibre equations are detected independently in degrees 60,
-- 63 and 64. Consequently the measurements in the preceding degrees
-- can all be made before taking the fibre.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInjective)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)

private module ProbeReconstruction where
  -- The two tests in the top dimension use the corrected ninth
  -- coefficient. On the lower dimensions one K₄₈ test suffices.
  open IsGroupHom

  open import TowerProbeEquations using (target; module I; module C; module From)
  open import ProbeTargetCover using (g; t)
  open import ProbeTargetWords using (s₅; s₈; s₆₂; s₉; s₆₃; s₇₂)
  open import TowerProbe using (G; ir; iv)
  open import SteenrodCoefficient using (module Window; module B)
  open import BinarySubspace using (Subspace; has)
  import ProbeDecoder
  import ProbeMatrix as M

  module Test60 (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h)
      (r : Window.Basis.Extend 47 12) (cover : (P : Subspace (H target 60)) →
        has P s₅ →
        (x : fst (H target 60)) → has P x) where
    module D = ProbeDecoder.At (H target 60) (At.red-two target 60) using (Entry; correct; hit; skip)
    module J5 = M.R60 c e r M.w5 using (module X; on5; row)
    b0 : D.Entry
    b0 = s₅ , J5.row
    l0 = b0 ∷ []
    abstract
      detects : (x : fst (H target 60)) →
        coHomFun∙ 60 (From.equations c ∘∙ ir) x ≡ 0ₕ∙ 60 →
        x ≡ 0ₕ∙ 60
      detects x a = sym (cover (D.correct l0) p5 x)
        ∙ D.skip {s = []} {x = x} {e = b0} (cong (fst J5.X.χ) a ∙ pres1 (snd J5.X.χ)) (
            refl)
        where
        p5 : has (D.correct l0) s₅
        p5 = D.hit {s = []} {x = s₅} {c = snd b0} J5.on5 (
            refl)

  module Test63 (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h)
      (r : Window.Basis.Extend 47 15) (cover : (P : Subspace (H target 63)) →
        has P s₆₂ → has P s₈ →
        (x : fst (H target 63)) → has P x) where
    module D = ProbeDecoder.At (H target 63) (At.red-two target 63) using (Entry; correct; hit; skip)
    module J62 = M.R63 c e r M.w62 using (module X; on62; on8; row)
    module J8 = M.R63 c e r M.w8 using (module X; on62; on8; row)
    b1 : D.Entry
    b1 = s₈ , J8.row
    l1 = b1 ∷ []
    b0 : D.Entry
    b0 = s₆₂ , J62.row
    l0 = b0 ∷ l1
    abstract
      detects : (x : fst (H target 63)) →
        coHomFun∙ 63 (From.equations c ∘∙ ir) x ≡ 0ₕ∙ 63 →
        x ≡ 0ₕ∙ 63
      detects x a = sym (cover (D.correct l0) p62 p8 x)
        ∙ D.skip {s = l1} {x = x} {e = b0} (cong (fst J62.X.χ) a ∙ pres1 (snd J62.X.χ)) (
            D.skip {s = []} {x = x} {e = b1} (cong (fst J8.X.χ) a ∙ pres1 (snd J8.X.χ)) (
            refl))
        where
        p62 : has (D.correct l0) s₆₂
        p62 = D.hit {s = l1} {x = s₆₂} {c = snd b0} J62.on62 (
            D.skip {s = []} {x = s₆₂} {e = b1} J8.on62 (
            refl))
        p8 : has (D.correct l0) s₈
        p8 = D.skip {s = l1} {x = s₈} {e = b0} J62.on8 (
            D.hit {s = []} {x = s₈} {c = snd b1} J8.on8 (
            refl))

  module Test64 (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h)
      (r : Window.Basis.Extend 47 16) (v : Window.Basis.Extend 50 13)
      (cover : (P : Subspace (H target 64)) →
        has P s₆₃ → has P s₇₂ → has P s₉ → has P ∣ g ∣₂ → has P ∣ t ∣₂ →
        (x : fst (H target 64)) → has P x) where
    module D = ProbeDecoder.At (H target 64) (At.red-two target 64) using (Entry; correct; hit; skip)
    module J63 = M.R64 c e r M.w63 using (module X; on63; on72; on9; ong; ont; row)
    module J72 = M.R64 c e r M.w72 using (module X; on63; on72; on9; ong; ont; row)
    module J9 = M.V64 c e v M.w9 using (module X; on63; on72; on9; ong; ont; row)
    module Jg = M.V64 c e v M.wg using (module X; on63; on72; on9; ong; ont; row)
    module Jt = M.V64 c e v M.wt using (module X; on63; on72; on9; ong; ont; row)
    b4 : D.Entry
    b4 = ∣ t ∣₂ , Jt.row
    l4 = b4 ∷ []
    b3 : D.Entry
    b3 = ∣ g ∣₂ , Jg.row
    l3 = b3 ∷ l4
    b2 : D.Entry
    b2 = s₉ , addGroupHom (H target 64) Scalars J9.row J72.row
    l2 = b2 ∷ l3
    b1 : D.Entry
    b1 = s₇₂ , J72.row
    l1 = b1 ∷ l2
    b0 : D.Entry
    b0 = s₆₃ , J63.row
    l0 = b0 ∷ l1
    abstract
      detects : (x : fst (H target 64)) →
        coHomFun∙ 64 (From.equations c ∘∙ ir) x ≡ 0ₕ∙ 64 →
        coHomFun∙ 64 (From.equations c ∘∙ iv) x ≡ 0ₕ∙ 64 → x ≡ 0ₕ∙ 64
      detects x a b = sym (cover (D.correct l0) p63 p72 p9 pg ptop x)
        ∙ D.skip {s = l1} {x = x} {e = b0} (cong (fst J63.X.χ) a ∙ pres1 (snd J63.X.χ)) (
            D.skip {s = l2} {x = x} {e = b1} (cong (fst J72.X.χ) a ∙ pres1 (snd J72.X.χ)) (
            D.skip {s = l3} {x = x} {e = b2} (cong₂ B._+_ (cong (fst J9.X.χ) b ∙ pres1 (snd J9.X.χ)) (cong (fst J72.X.χ) a ∙ pres1 (snd J72.X.χ))) (
            D.skip {s = l4} {x = x} {e = b3} (cong (fst Jg.X.χ) b ∙ pres1 (snd Jg.X.χ)) (
            D.skip {s = []} {x = x} {e = b4} (cong (fst Jt.X.χ) b ∙ pres1 (snd Jt.X.χ)) (
            refl)))))
        where
        p63 : has (D.correct l0) s₆₃
        p63 = D.hit {s = l1} {x = s₆₃} {c = snd b0} J63.on63 (
            D.skip {s = l2} {x = s₆₃} {e = b1} J72.on63 (
            D.skip {s = l3} {x = s₆₃} {e = b2} (cong₂ B._+_ J9.on63 J72.on63) (
            D.skip {s = l4} {x = s₆₃} {e = b3} Jg.on63 (
            D.skip {s = []} {x = s₆₃} {e = b4} Jt.on63 (
            refl)))))
        p72 : has (D.correct l0) s₇₂
        p72 = D.skip {s = l1} {x = s₇₂} {e = b0} J63.on72 (
            D.hit {s = l2} {x = s₇₂} {c = snd b1} J72.on72 (
            D.skip {s = l3} {x = s₇₂} {e = b2} (cong₂ B._+_ J9.on72 J72.on72) (
            D.skip {s = l4} {x = s₇₂} {e = b3} Jg.on72 (
            D.skip {s = []} {x = s₇₂} {e = b4} Jt.on72 (
            refl)))))
        p9 : has (D.correct l0) s₉
        p9 = D.skip {s = l1} {x = s₉} {e = b0} J63.on9 (
            D.skip {s = l2} {x = s₉} {e = b1} J72.on9 (
            D.hit {s = l3} {x = s₉} {c = snd b2} (cong₂ B._+_ J9.on9 J72.on9) (
            D.skip {s = l4} {x = s₉} {e = b3} Jg.on9 (
            D.skip {s = []} {x = s₉} {e = b4} Jt.on9 (
            refl)))))
        pg : has (D.correct l0) ∣ g ∣₂
        pg = D.skip {s = l1} {x = ∣ g ∣₂} {e = b0} J63.ong (
            D.skip {s = l2} {x = ∣ g ∣₂} {e = b1} J72.ong (
            D.skip {s = l3} {x = ∣ g ∣₂} {e = b2} (cong₂ B._+_ J9.ong J72.ong) (
            D.hit {s = l4} {x = ∣ g ∣₂} {c = snd b3} Jg.ong (
            D.skip {s = []} {x = ∣ g ∣₂} {e = b4} Jt.ong (
            refl)))))
        ptop : has (D.correct l0) ∣ t ∣₂
        ptop = D.skip {s = l1} {x = ∣ t ∣₂} {e = b0} J63.ont (
            D.skip {s = l2} {x = ∣ t ∣₂} {e = b1} J72.ont (
            D.skip {s = l3} {x = ∣ t ∣₂} {e = b2} (cong₂ B._+_ J9.ont J72.ont) (
            D.skip {s = l4} {x = ∣ t ∣₂} {e = b3} Jg.ont (
            D.hit {s = []} {x = ∣ t ∣₂} {c = snd b4} Jt.ont (
            refl)))))

open IsGroupHom

open import TowerProbeEquations using (target; module I; module C; module From)
open import ProbeTargetCover using (connected)
open import TowerProbe using (G; P; ir; iv)
open import TowerProbeFibres using (V′; U₀; j; p)
open import TowerProbeRange using (source)
open import TowerProbeFibreReadings using (injective64)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
import ProbeTargetSpan as Span
private module Tests = ProbeReconstruction using (module Test60; module Test63; module Test64)
import StableFiberPullback
import SingleEMBasis
import TowerProbeRange
open import Cubical.Foundations.Equiv using (invEq; secEq; _≃_)

iₚ : P →∙ U₀
iₚ = (λ y → y , pt V′ , pt (K 48)) , refl
iᵣ : K 48 →∙ U₀
iᵣ = (λ y → pt P , pt V′ , y) , refl
iᵥ : V′ →∙ U₀
iᵥ = (λ y → pt P , y , pt (K 48)) , refl

module Over (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open From c public
  module A = StableFiberPullback.At 40 f source (isConnectedSubtr 43 13 connected) ℤ/2
    using (module Range; connected)
  private module L = A.Range 59 (22 , refl) using (onto)
  private module M = A.Range 62 (19 , refl) using (onto)
  module N = A.Range 63 (18 , refl) using (onto; from-target)

  private
    module F (d : ℕ) = Functor ℤ/2 d
    abstract
      third : (d : ℕ) (x : fst (H target d)) → coHomFun∙ d f x ≡ 0ₕ∙ d →
        coHomFun∙ d (equations ∘∙ ir) x ≡ 0ₕ∙ d
      third d x t = F.homotopy d (equations ∘∙ ir) (f ∘∙ iᵣ) (λ _ → refl) x
        ∙ sym (F.compose d iᵣ f x) ∙ cong (coHomFun∙ d iᵣ) t ∙ pres1 (snd (coHomHom∙ d iᵣ))

      second : (x : fst (H target 64)) → coHomFun∙ 64 f x ≡ 0ₕ∙ 64 →
        coHomFun∙ 64 (equations ∘∙ iv) x ≡ 0ₕ∙ 64
      second x t = injective64 _ (F.compose 64 j (equations ∘∙ iv) x
        ∙ F.homotopy 64 ((equations ∘∙ iv) ∘∙ j) (f ∘∙ iᵥ) (λ _ → refl) x
        ∙ sym (F.compose 64 iᵥ f x) ∙ cong (coHomFun∙ 64 iᵥ) t ∙ pres1 (snd (coHomHom∙ 64 iᵥ)))

      mono60 : isInjective (coHomHom∙ {G = ℤ/2} 60 f)
      mono60 x t = Tests.Test60.detects c e (SingleEMBasis.Window.extend 47 12 (35 , refl))
        Span.span60 x (third 60 x t)

      mono63 : isInjective (coHomHom∙ {G = ℤ/2} 63 f)
      mono63 x t = Tests.Test63.detects c e (SingleEMBasis.Window.extend 47 15 (32 , refl))
        Span.span63 x (third 63 x t)

      mono64 : isInjective (coHomHom∙ {G = ℤ/2} 64 f)
      mono64 x t = Tests.Test64.detects c e (SingleEMBasis.Window.extend 47 16 (31 , refl))
        (SingleEMBasis.Window.extend 50 13 (37 , refl)) Span.span64 x (third 64 x t) (second x t)

  abstract
    pull59 : (x : fst (H U 59)) → T.∥ Σ[ y ∈ fst (H G 59) ] coHomFun∙ 59 to-G y ≡ x ∥₁
    pull59 x = T.map (λ { (v , t) → invEq e₀ v , sym (F.compose 59 p₀ p (invEq e₀ v))
      ∙ cong (coHomFun∙ 59 p₀) (secEq e₀ v) ∙ t }) (L.onto mono60 x)
      where
      e₀ : fst (H G 59) ≃ fst (H U₀ 59)
      e₀ = fst (TowerProbeRange.In.e 59 (1 , refl))

    pull62 : isSurjective (coHomHom∙ {G = ℤ/2} 62 p₀)
    pull62 = M.onto mono63

    pull63 : isSurjective (coHomHom∙ {G = ℤ/2} 63 p₀)
    pull63 = N.onto mono64

    injective : isInjective (coHomHom∙ {G = ℤ/2} 64 f)
    injective = mono64
