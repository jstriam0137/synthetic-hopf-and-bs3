{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.PowerCoefficients where

-- Place the degree-nine and degree-twelve coefficient models in a
-- common target. Each comparison agrees with integral reduction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_; 0ₖ)
open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn→ΩKn+1; Kn≃ΩKn+1)
open import StemSeven.JamesModThree using (module At; module Nine; module Twelve)
open import StemSeven.LoopCoefficient using (module Down; triple)
import StemSeven.CubeReduction as First

module Fourteen = At 13
T₁₄ : Pointed₀
T₁₄ = Fourteen.Z , Fourteen.ρ (0ₖ 14)
T₁₃ = Ω T₁₄
T₁₂ = Ω T₁₃
T₁₁ = Ω T₁₂
T₁₀ = Ω T₁₁
T₉ = Ω T₁₀

private
  inject : coHomK-ptd 14 →∙ T₁₄
  inject = Fourteen.ρ , refl
  base : Fourteen.Z
  base = Tr.∣ P.inl tt ∣ₕ
  seam : (x : coHomK 14) → base ≡ Fourteen.ρ (triple x)
  seam x i = Tr.∣ P.push x i ∣ₕ
  nil : (x : coHomK 14) → Fourteen.ρ (triple x) ≡ pt T₁₄
  nil x = sym (seam x) ∙ seam (0ₖ 14)

module D₁₃ = Down 12 T₁₄ inject nil
module D₁₂ = Down 11 T₁₃ D₁₃.op D₁₃.three
module D₁₁ = Down 10 T₁₂ D₁₂.op D₁₂.three
module D₁₀ = Down 9 T₁₁ D₁₁.op D₁₁.three
module D₉ = Down 8 T₁₀ D₁₀.op D₁₀.three

l₁₄ : isOfHLevel 16 (typ T₁₄)
l₁₄ = Fourteen.truncated
l₁₃ : isOfHLevel 15 (typ T₁₃)
l₁₃ = isOfHLevelPath' 15 l₁₄ _ _
l₁₂ : isOfHLevel 14 (typ T₁₂)
l₁₂ = isOfHLevelPath' 14 l₁₃ _ _
l₁₁ : isOfHLevel 13 (typ T₁₁)
l₁₁ = isOfHLevelPath' 13 l₁₂ _ _
l₁₀ : isOfHLevel 12 (typ T₁₀)
l₁₀ = isOfHLevelPath' 12 l₁₁ _ _
l₉ : isOfHLevel 11 (typ T₉)
l₉ = isOfHLevelPath' 11 l₁₀ _ _

private
  lift₉ : Nine.C → typ T₉
  lift₉ (P.inl tt) = refl
  lift₉ (P.inr x) = fst D₉.op x
  lift₉ (P.push x i) = D₉.three x (~ i)

  lift₁₂ : Twelve.C → typ T₁₂
  lift₁₂ (P.inl tt) = refl
  lift₁₂ (P.inr x) = fst D₁₂.op x
  lift₁₂ (P.push x i) = D₁₂.three x (~ i)

raise₉ : First.Y →∙ T₉
raise₉ = Tr.rec l₉ lift₉ , snd D₉.op

raise₁₂ : Twelve.Z → typ T₁₂
raise₁₂ = Tr.rec l₁₂ lift₁₂

abstract
  reduction₁₄ : isConnectedFun 15 Fourteen.ρ
  reduction₁₄ = isConnectedComp Tr.∣_∣ₕ P.inr 15
    (isConnectedFunSubtr 15 1 _ (elim.isConnectedPrecompose Tr.∣_∣ₕ 16
      (λ F → (λ s → Tr.elim (λ z → F z .snd) s) , λ s → refl)))
    (inrConnected 15 (λ _ → tt) Fourteen.three
      (isConnected→isConnectedFun 15 (isConnectedKn 13)))


  reduction₁₃ : isConnectedFun 14 (fst D₁₃.op)
  reduction₁₃ = subst (isConnectedFun 14) (funExt λ x → sym (D₁₃.loop x))
    (isConnectedComp (fst (Ω→ inject)) (Kn→ΩKn+1 13) 14
      (isConnectedΩ→ 14 inject reduction₁₄)
      (isEquiv→isConnected (Kn→ΩKn+1 13)
        (snd (Kn≃ΩKn+1 {n = 13})) 14))


  private
    exponent-from : (B : Pointed₀) (l : isOfHLevel 15 (typ (Ω B))) (f : coHomK 13 → typ (Ω B))
      → isConnectedFun 14 f → ((x y : coHomK 13) → f (x +ₖ y) ≡ f x ∙ f y)
      → ((x : coHomK 13) → f (triple x) ≡ refl)
      → (p : typ (Ω B)) → p ∙ (p ∙ p) ≡ refl
    exponent-from B l f c add kill = Iso.inv (elim.isIsoPrecompose f 14
      (λ p → (p ∙ (p ∙ p) ≡ refl) , isOfHLevelPath' 14 l _ _) c)
      (λ x → sym (add x (x +ₖ x) ∙ cong (f x ∙_) (add x x)) ∙ kill x)

  exponent : (p : typ T₁₃) → p ∙ (p ∙ p) ≡ refl
  exponent = exponent-from T₁₄ l₁₃ (fst D₁₃.op) reduction₁₃ D₁₃.add D₁₃.three
