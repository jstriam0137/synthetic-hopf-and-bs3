{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TwelfthCoefficient where

-- The comparison from the original coefficient space to the double
-- loop model is an equivalence, with a prescribed effect on reductions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₕ_)
open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn→ΩKn+1; Kn≃ΩKn+1)
open import StemSeven.JamesModThree using (module Twelve)
open import StemSeven.CoefficientSphere using (Constant; detect)
open import StemSeven.PowerCoefficients
open import StemSeven.FourteenKernel using (exact)
open import StemSeven.CubeKernel using (Exact)
open import StemSeven.CubeSuspension using (Div)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open Twelve using (ρ; Z; K; C; three)

private
  S = S₊ 12
  b = 0ₖ 12
  top : Z
  top = Tr.∣ P.inl tt ∣ₕ
  seam : (x : K) → top ≡ ρ (three x)
  seam x i = Tr.∣ P.push x i ∣ₕ

  abstract
    small : isConnectedFun 13 ρ
    small = isConnectedComp Tr.∣_∣ₕ P.inr 13
      (isConnectedFunSubtr 13 1 _ (elim.isConnectedPrecompose Tr.∣_∣ₕ 14
        (λ F → (λ s → Tr.elim (λ z → F z .snd) s) , λ s → refl)))
      (inrConnected 13 (λ _ → tt) three
        (isConnected→isConnectedFun 13 (isConnectedKn 11)))

    large : isConnectedFun 13 (fst D₁₂.op)
    large = subst (isConnectedFun 13) (funExt λ x → sym (D₁₂.loop x))
      (isConnectedComp (fst (Ω→ D₁₃.op)) (Kn→ΩKn+1 12) 13
        (isConnectedΩ→ 13 D₁₃.op reduction₁₃)
        (isEquiv→isConnected _ (snd (Kn≃ΩKn+1 {n = 12})) 13))

    comparison-connected : isConnectedFun 13 raise₁₂
    comparison-connected = isConnectedFunCancel ρ raise₁₂ 12 (isConnectedFunSubtr 12 1 ρ small) large

    trivial : (g : S → K) → Div 12 ST.∣ g ∣₂ → PT.∥ Constant (ρ ∘ g) ∥₁
    trivial g = PT.rec PT.squash₁ (λ { (y , eq) → convert y eq })
      where
      convert : (y : coHom 12 S) → y +ₕ (y +ₕ y) ≡ ST.∣ g ∣₂ → PT.∥ Constant (ρ ∘ g) ∥₁
      convert = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → PT.squash₁)) λ f e →
        PT.map (λ p → ρ b , λ t → cong ρ (sym (funExt⁻ p t))
          ∙ sym (seam (f t)) ∙ seam b) (Iso.fun ST.PathIdTrunc₀Iso e)

    connected : isConnected 13 (typ T₁₂)
    connected = isConnectedPath 13
      (isConnectedPath 14 Fourteen.connected (pt T₁₄) (pt T₁₄)) (pt T₁₃) (pt T₁₃)

    convert-kernel : (T : Pointed₀) (f : coHomK-ptd 12 →∙ T) →
      isConnected 13 (typ T) → Exact 12 T f →
      (g : S → K) → Constant (fst f ∘ g) → PT.∥ Constant (ρ ∘ g) ∥₁
    convert-kernel T f c ex g (z , h) = PT.rec PT.squash₁
      (λ p → trivial g (ex S (Dim.sphere 12) g (λ t → h t ∙ p)))
      (Dim.inhabited (isConnectedSubtr 1 11 (isConnectedPath 12 c z (pt T))))

    kernel : (g : S → K) → Constant (fst D₁₂.op ∘ g) → PT.∥ Constant (ρ ∘ g) ∥₁
    kernel = convert-kernel T₁₂ D₁₂.op connected exact

comparison : Z ≃ typ T₁₂
comparison = raise₁₂ , detect 12 ρ raise₁₂ Twelve.truncated l₁₂ small comparison-connected kernel

abstract
  agreement : (x : K) → invEq comparison (fst D₁₂.op x) ≡ ρ x
  agreement x = retEq comparison (ρ x)

