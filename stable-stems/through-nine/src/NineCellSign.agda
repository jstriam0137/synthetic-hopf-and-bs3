{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineCellSign where

-- A Thom coordinate for the circle family pulled back from K(ℤ,2).
-- The fibrewise cup generator uses the path defining a point of the
-- bundle. Its sign under negation is therefore explicit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.S1 using (isGroupoidS¹)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid; suspFun; congSuspEquiv)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as T
import Cubical.HITs.PropositionalTruncation as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isOfHLevel↑∙; isOfHLevel→∙EM)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (0ₖ; -ₖ_; -ₖ^2)
open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn≃ΩKn+1)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (0ₖ-⌣ₖ; ⌣ₖ-0ₖ; -Distₗ; -Distᵣ)
open import StemSeven.ProjectiveExtension using (L)
open import NineCellInversion using (D; five)
import CohomologyCoordinates as C
import CoefficientShift as Shift
import DividedCoordinates as DC

open import NineCellThom using (B; o; F; Q; orientation)
import NineCellThom as Thom
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
import OddJames

private
  reverse : {z w : B} → -ₖ z ≡ w → F z → F w
  reverse e p = cong -ₖ_ p ∙ e

  sign : {z w : B} (e : -ₖ z ≡ w) (u : typ (Q z)) →
    orientation w (suspFun (reverse e) u) ≡ -ₖ orientation z u
  sign e north = refl
  sign e south = sym e
  sign e (merid p i) j = compPath-filler (cong -ₖ_ p) e (~ j) i

  together : (a : B) (d : coHomK 10) → (-ₖ a) ⌣ₖ (-ₖ d) ≡ a ⌣ₖ d
  together a d = sym (-Distₗ 2 10 a (-ₖ d))
    ∙ cong -ₖ_ (sym (-Distᵣ 2 10 a d)) ∙ -ₖ^2 _

module On (b : L → B) (e : (x : L) → -ₖ b x ≡ b (sym x)) (A : AbGroup ℓ-zero) where
  R = Σ L (F ∘ b)
  flip : R → R
  flip (x , p) = sym x , reverse (e x) p

  private
    module V = Thom.On A
    X = EM A 11
    Y = EM A 12
    a = pt V.Y
    j : Iso X (a ≡ a)
    j = Iso-EM-ΩEM+1 11

    Sec = (x : L) → typ (Q (b x)) → Y
    reflection : Sec → Sec
    reflection u x = u (sym x) ∘ suspFun (reverse (e x))

    -- The Thom coordinate has two signs. They cancel because the
    -- coefficient is read on the odd divided power D₅.
    invariant : (u : (x : L) → typ (V.N (b x))) →
      P.∥ reflection (λ x → fst (u x)) ≡ (λ x → fst (u x)) ∥₁
    invariant u = P.rec P.squash₁ (λ { (f , r) → P.map (λ d → funExt λ x → funExt λ t →
        let s = suspFun (reverse (e x)) t in
        cong (λ h → fst h s) (r (sym x))
        ∙ cong (fst f) (cong₂ _⌣ₖ_ (sign (e x) t) (funExt⁻ d x) ∙ together (orientation (b x) t) (D x))
        ∙ sym (cong (λ h → fst h t) (r x)))
      (Iso.fun (S.PathIdTrunc₀Iso {a = D ∘ sym} {b = -ₖ_ ∘ D}) five) })
      (V.represent b u)

    make : (R → X) → (x : L) → typ (V.N (b x))
    make h x = m , refl
      where
      m : typ (Q (b x)) → Y
      m north = a
      m south = a
      m (merid p i) = Iso.fun j (h (x , p)) i

    vanish : (g : L → a ≡ a) → P.∥ g ≡ (λ _ → refl) ∥₁
    vanish g = P.map (λ q → funExt λ x → sym (Iso.sec j (g x))
      ∙ cong (Iso.fun j) (funExt⁻ q x) ∙ Iso.sec j refl)
      (Iso.fun (S.PathIdTrunc₀Iso {a = Iso.inv j ∘ g} {b = λ _ → Iso.inv j refl})
        (isContr→isProp (OddJames.On.three A 5) _ _))

    close-square : {p q r s : a ≡ a} → r ≡ refl → s ≡ refl → Square p q r s → p ≡ q
    close-square {p} {q} h k t = subst2 (Square p q) h k t

    descend : (h : R → X) → reflection (λ x → fst (make h x)) ≡ (λ x → fst (make h x)) →
      P.∥ h ∘ flip ≡ h ∥₁
    descend h t = P.map2 (λ n s → funExt λ { (x , p) → isoFunInjective j _ _
      (close-square (funExt⁻ n x) (funExt⁻ s x) (λ i k → t i x (merid p k))) })
      (vanish (λ x i → t i x north)) (vanish (λ x i → t i x south))

  abstract
    fixed : (h : R → X) → P.∥ h ∘ flip ≡ h ∥₁
    fixed h = P.rec P.squash₁ (descend h) (invariant (make h))
