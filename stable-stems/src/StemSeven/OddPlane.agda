{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.OddPlane where

-- An odd operation in degree twelve vanishes on the projective plane
-- provided its restriction to the first projective stage vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Join as Jn
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; -ₖ_)
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1; Kn≃ΩKn+1; Kn→ΩKn+10ₖ)
import StemSeven.CompareProjective as C
import StemSeven.ProjectiveNull as N
open import StemSeven.MiddleEven
open import StemSeven.PowerCoefficients

abstract
  connected : isConnected 13 (typ T₁₂)
  connected = isConnectedPath 13
    (isConnectedPath 14 Fourteen.connected (pt T₁₄) (pt T₁₄)) (pt T₁₃) (pt T₁₃)

  reduce₁₂ : isConnectedFun 13 (fst D₁₂.op)
  reduce₁₂ = subst (isConnectedFun 13) (funExt λ x → sym (D₁₂.loop x))
    (isConnectedComp (fst (Ω→ D₁₃.op)) (Kn→ΩKn+1 12) 13
      (isConnectedΩ→ 13 D₁₃.op reduction₁₃)
      (isEquiv→isConnected _ (snd (Kn≃ΩKn+1 {n = 12})) 13))

  reduce₁₁ : isConnectedFun 12 (fst D₁₁.op)
  reduce₁₁ = subst (isConnectedFun 12) (funExt λ x → sym (D₁₁.loop x))
    (isConnectedComp (fst (Ω→ D₁₂.op)) (Kn→ΩKn+1 11) 12
      (isConnectedΩ→ 12 D₁₂.op reduce₁₂)
      (isEquiv→isConnected _ (snd (Kn≃ΩKn+1 {n = 11})) 12))

  exponent-of : (T : Pointed₀) (l : isOfHLevel 14 (typ (Ω T))) (d : coHomK 12 → typ (Ω T))
    → isConnectedFun 13 d → ((x y : coHomK 12) → d (x +ₖ y) ≡ d x ∙ d y)
    → ((x : coHomK 12) → d (x +ₖ (x +ₖ x)) ≡ refl)
    → (p : typ (Ω T)) → p ∙ (p ∙ p) ≡ refl
  exponent-of T l d red add three = Iso.inv (elim.isIsoPrecompose d 13
    (λ p → (p ∙ (p ∙ p) ≡ refl) , isOfHLevelPath' 13 l _ _) red)
    (λ x → sym (add x (x +ₖ x) ∙ cong (d x ∙_) (add x x)) ∙ three x)

  trivial-at : (T : Pointed₀) (period : (x : typ (Ω T)) → x ∙ (x ∙ x) ≡ refl) → (p : typ (Ω T)) → p ≡ sym p → p ≡ refl
  trivial-at T period p e = rUnit p ∙ cong (p ∙_) (sym (rCancel p) ∙ cong (p ∙_) (sym e)) ∙ period p

  period : (p : typ T₁₂) → p ∙ (p ∙ p) ≡ refl
  period = exponent-of T₁₃ l₁₂ (fst D₁₂.op) reduce₁₂ D₁₂.add D₁₂.three

  trivial : (p : typ T₁₂) → p ≡ sym p → p ≡ refl
  trivial = trivial-at T₁₃ period

module Generic (T : Pointed₀) (conn : isConnected 13 (typ (Ω T))) (level : isOfHLevel 14 (typ (Ω T)))
  (triv : (p : typ (Ω T)) → p ≡ sym p → p ≡ refl) where
  Vanish : typ (Ω T) → Type₀
  Vanish y = (f : X → y ≡ y) → ((x : X) → f (-ₖ x) ≡ sym (f x)) →
    PT.∥ ((x : X) → f x ≡ f o) ∥₁

  Low : Type₀
  Low = Vanish refl
  module Apply (low : Low) (f : coHomK 4 → typ (Ω T)) (odd : (x : coHomK 4) → f (-ₖ x) ≡ sym (f x)) where
    module F = N.On K f refl
    module P = F.P
    b = 0ₖ 4
    y = f b
    p : y ≡ refl
    p = triv y (odd b)
    private
      g : coHomK 4 → typ (Ω T)
      g x = f (-ₖ x)
      module D = C.On K f g
      u : X → y ≡ y
      u x = cong f (j x)
      loops : PT.∥ ((x : X) → u x ≡ u o) ∥₁
      loops = subst Vanish (sym p) low u (λ x → cong (cong f) (reverse x))
      abstract
        first : PT.∥ F.At 1 ∥₁
        first = PT.map (λ h → F.extend 0 (F.begin p)
          (sym (u o) ∙ p , λ t → cong (λ a → sym a ∙ p)
            (cong (cong f) (sym (secEq (Kn≃ΩKn+1 {n = 3}) t))
             ∙ h (invEq (Kn≃ΩKn+1 {n = 3}) t)))) loops

        next : F.At 1 → PT.∥ F.At 2 ∥₁
        next h = PT.map (λ e w → triv (f (fst w))
           (D.compare 1 refl p p h k (λ t → cong (sym p ∙_) (sym (e t))) w ∙ odd (fst w)))
           (JoinEven.invariant (y ≡ refl) (isConnectedPath 12 conn y refl)
             (isOfHLevelPath' 13 level y refl) (F.obstruction 1 h))
          where
          k : (w : P.HP 1) → g (fst w) ≡ refl
          k (x , t) = h ((-ₖ x) , Jn.join→ (cong (-ₖ_ {n = 4})) (cong (-ₖ_ {n = 4})) t)

    abstract
      plane : PT.∥ F.At 2 ∥₁
      plane = PT.rec PT.squash₁ next first

module Model = Generic T₁₃ connected l₁₂ trivial
open Model public using (Low) renaming (module Apply to On)
