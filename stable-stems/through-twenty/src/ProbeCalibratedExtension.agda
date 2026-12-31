{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeCalibratedExtension where

-- Combine the three markings with the fibre exact sequence to
-- extend the character. The extension requires no choice of a basis
-- of the middle cohomology group.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.PropositionalTruncation as T
open import AdamsTerms using (H; module At)
open import ProbeCharacter using (χ; module B)
import ProbeDecoder
open import ProbeCalibratedBasis using (κ₁; κ₂; κ₃; Y; Reading; Basis)
import MeasuredFibreClass as Mark
import CalibratedCharacter as C
import StableFiberCohomology as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom

module From {X D : Pointed₀} (f : D →∙ Y) (p : D →∙ X) (test : χ X)
  (d : isConnected 42 (typ D)) (c : isConnected 43 (typ Y))
  (u : fst (H X 59)) (live : fst test u ≡ true)
  (onto : isSurjective (coHomHom∙ {G = ℤ/2} 59 p)) where

  V = fiber∙ f
  π : V →∙ X
  π = p ∘∙ (fst , refl)

  private
    module A = LES.At 40 f d c using (module Range; p)
    module L = A.Range ℤ/2 59 (22 , refl) using (module D; module High; boundary; kernel; δ)
    open L using (δ)
    module F = Exact.Functor ℤ/2 59 using (compose)
    r = A.p
    m = coHomHom∙ {G = ℤ/2} 59 π
    module M = C.Over m test δ (At.red-two V 59)
      using (module Extend; module One; module Shift; Correction; join)

    abstract
      lands : (x : fst (H X 59)) → isInKer δ (fst m x)
      lands x = cong (fst δ) (sym (F.compose r p x))
        ∙ cong L.High.down (L.D.connecting-restriction-zero (coHomFun∙ 59 p x)) ∙ pres1 (snd (invGroupEquiv L.High.iso))

      covers : (v : fst (H V 59)) → isInKer δ v → isInIm m v
      covers v e = T.rec T.squash₁ (λ { (z , h) →
        T.map (λ { (x , k) → x , sym (F.compose r p x) ∙ cong (coHomFun∙ 59 r) k ∙ h }) (onto z) })
        (L.D.kernel-connecting-image-restriction v
          (sym (L.boundary v) ∙ cong L.High.pull e ∙ pres1 (snd L.High.iso)))

    module Shift = M.Shift u live (lands u) using (move; preserves; recover; zero)
    module One (b : fst (H Y 60)) (e : Reading) (a : Mark.Mark f p test b) where
      private
        module R = M.One (At.red-two Y 60) b e using (make; observe)
        module W = Mark.Reading a using (Family; bit; compare; exists; point; transgress)
        t : W.Family → fst (H V 59)
        t x = Shift.move (W.point x) (W.bit x)

      line : M.Correction R.observe
      line = R.make W.Family W.exists t
        (λ x → Shift.preserves (W.point x) (W.bit x)
          ∙ cong L.High.down (sym (W.transgress x)) ∙ retEq (fst L.High.iso) b)
        (λ x y → Shift.zero (W.point x) (W.point y) (W.bit x) (W.bit y) (W.compare x y))

  module Given (e₁ e₂ e₃ : Reading) (basis : Basis f e₁ e₂ e₃)
    (base : (x : fst (H X 59)) → coHomFun∙ 59 π x ≡ 0ₕ∙ 59 → fst test x ≡ false)
    (m₁ : Mark.Mark f p test κ₁) (m₂ : Mark.Mark f p test κ₂) (m₃ : Mark.Mark f p test κ₃) where
    private
      module A₁ = Mark.Reading m₁ using (Family; bit; exists; point)
      module A₂ = Mark.Reading m₂ using (Family; bit; exists; point)
      module A₃ = Mark.Reading m₃ using (Family; bit; exists; point)
      module G = AbGroupStr (snd (H V 59))
      module S = ProbeDecoder.At (H V 59) (At.red-two V 59) using (scale)
      corrections = M.join (One.line κ₁ e₁ m₁) (M.join (One.line κ₂ e₂ m₂) (One.line κ₃ e₃ m₃))
      module R = M.Extend corrections
        base covers lands (λ v → basis (fst δ v) (L.kernel v)) using (agrees; annihilates; character)

    character : χ V
    character = R.character

    abstract
      agrees : (x : fst (H X 59)) → fst character (coHomFun∙ 59 π x) ≡ fst test x
      agrees = R.agrees

    -- Check the calibrated values on the original (unshifted)
    -- families without choosing a representative in another family.
    private
      abstract
        calibrated : (x : A₁.Family) (y : A₂.Family) (z : A₃.Family)
          (t : fst (H Y 60)) → coHomFun∙ 60 f t ≡ 0ₕ∙ 60 →
          fst character
            (S.scale (Shift.move (A₁.point x) (A₁.bit x)) (fst e₁ t) G.+
              (S.scale (Shift.move (A₂.point y) (A₂.bit y)) (fst e₂ t) G.+
               S.scale (Shift.move (A₃.point z) (A₃.bit z)) (fst e₃ t))) ≡ false
        calibrated x y z t h = R.annihilates (x , y , z) t (basis t h)

        lands-mark : (t : fst (H Y 60)) (a : Mark.Mark f p test t)
          (x : Mark.Reading.Family a) → coHomFun∙ 60 f t ≡ 0ₕ∙ 60
        lands-mark t a x = cong (coHomFun∙ 60 f)
          (sym (cong L.High.down (sym (Mark.Reading.transgress a x)) ∙ retEq (fst L.High.iso) t))
          ∙ L.kernel (Mark.Reading.point a x)

      combination : A₁.Family → A₂.Family → A₃.Family → Bool → Bool → Bool → fst (H V 59)
      combination x y z i j k = S.scale (Shift.move (A₁.point x) (A₁.bit x)) i G.+
        (S.scale (Shift.move (A₂.point y) (A₂.bit y)) j G.+ S.scale (Shift.move (A₃.point z) (A₃.bit z)) k)

    abstract
      first : fst e₁ κ₁ ≡ true → fst e₂ κ₁ ≡ false → fst e₃ κ₁ ≡ false →
        (x : A₁.Family) → fst character (A₁.point x) ≡ A₁.bit x
      first a b c x = T.rec2 (B.is-set _ _) (λ y z →
        Shift.recover character agrees (A₁.point x) (A₁.bit x) (cong (fst character)
          (sym (cong₃ (combination x y z) a b c ∙ cong (Shift.move (A₁.point x) (A₁.bit x) G.+_) (G.+IdR G.0g) ∙ G.+IdR _))
          ∙ calibrated x y z κ₁ (lands-mark κ₁ m₁ x))) A₂.exists A₃.exists

      second : fst e₁ κ₂ ≡ false → fst e₂ κ₂ ≡ true → fst e₃ κ₂ ≡ false →
        (y : A₂.Family) → fst character (A₂.point y) ≡ A₂.bit y
      second a b c y = T.rec2 (B.is-set _ _) (λ x z →
        Shift.recover character agrees (A₂.point y) (A₂.bit y) (cong (fst character)
          (sym (cong₃ (combination x y z) a b c ∙ G.+IdL _ ∙ G.+IdR _))
          ∙ calibrated x y z κ₂ (lands-mark κ₂ m₂ y))) A₁.exists A₃.exists

      third : fst e₁ κ₃ ≡ false → fst e₂ κ₃ ≡ false → fst e₃ κ₃ ≡ true →
        (z : A₃.Family) → fst character (A₃.point z) ≡ A₃.bit z
      third a b c z = T.rec2 (B.is-set _ _) (λ x y →
        Shift.recover character agrees (A₃.point z) (A₃.bit z) (cong (fst character)
          (sym (cong₃ (combination x y z) a b c ∙ G.+IdL _ ∙ G.+IdL _))
          ∙ calibrated x y z κ₃ (lands-mark κ₃ m₃ z))) A₁.exists A₂.exists
