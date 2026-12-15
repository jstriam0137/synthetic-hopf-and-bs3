{-# OPTIONS --safe --cubical --guardedness #-}
module FiveVanish where

-- The two James word spaces are connected. In the case of S⁴,
-- degree two already vanishes by connectivity. Removing the
-- initial letter propagates this along degrees congruent to 2 mod 4.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ; pt)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (isoToPath)
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.James.Base as J
import Cubical.HITs.James.LoopSuspEquiv as L
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomPointedElim)
import OddJames

private
  V = typ (Ω (S₊∙ 5))
  words : V ≡ J.James (S₊∙ 4)
  words = isoToPath (equivToIso (L.ΩΣ≃J (S₊∙ 4) (isConnectedSubtr 2 3 (sphereConnected 4))))

  connected : isConnected 5 (J.James (S₊∙ 4))
  connected = subst (isConnected 5) words (isConnectedPath 5 (sphereConnected 5) _ _)

connected₂ : isConnected 2 (J.James (S₊∙ 2))
connected₂ = subst (isConnected 2)
  (isoToPath (equivToIso (L.ΩΣ≃J (S₊∙ 2) (isConnectedSubtr 2 1 (sphereConnected 2)))))
  (isConnectedSubtr 2 1 (isConnectedPath 3 (sphereConnected 3) _ _))

connected₄ : isConnected 2 (J.James (S₊∙ 4))
connected₄ = isConnectedSubtr 2 3 connected

module On (A : AbGroup ℓ-zero) where
  private
    module J₄ = OddJames.On A
    vanish : (k : ℕ) → isContr (J₄.H 4 (suc (suc (k · 4))))
    vanish zero = S.∣ (λ _ → pt (EM∙ A 2)) ∣₂ ,
      coHomPointedElim {G = A} 1 J.[] (λ _ → S.squash₂ _ _) λ f e →
        cong S.∣_∣₂ (funExt λ w → sym e ∙ cong (T.rec (hLevelEM A 2) f)
          (isContr→isProp (isConnectedSubtr 4 1 connected) T.∣ J.[] ∣ₕ T.∣ w ∣ₕ))
    vanish (suc k) = J₄.shift 3 (suc (suc (k · 4))) (vanish k)

  abstract
    degree : (k : ℕ) → isContr S.∥ (V → EM A (suc (suc (k · 4)))) ∥₂
    degree k = subst (λ Z → isContr S.∥ (Z → EM A (suc (suc (k · 4)))) ∥₂)
      (sym words) (vanish k)
