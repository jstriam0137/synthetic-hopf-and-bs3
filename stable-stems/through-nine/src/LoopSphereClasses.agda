{-# OPTIONS --safe --cubical --guardedness #-}
module LoopSphereClasses where

-- First cohomology coordinate and off-diagonal vanishing for ΩSᵈ⁺¹, d ≥ 2.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ; pt)
open import Cubical.Foundations.Equiv using (_≃_; equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso; isoToPath)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; +-assoc)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.James.Base as J
import Cubical.HITs.James.LoopSuspEquiv as L
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (module elim; isConnectedFun; isConnectedFunSubtr; isConnected; isConnectedPath; isConnectedSubtr; isConnectedSubtr')
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomPointedElim)
import OddJames

open import Cubical.HITs.Susp using (toSusp)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.ZCohomology.Base using (coHomK)
open import CohomologyCoordinates using (Coordinates)
import BottomCoordinate

open import Cubical.Foundations.Transport using (substComposite; transport⁻Transport)
open import Cubical.Foundations.Univalence using (uaβ)
open import Cubical.HITs.Susp using (merid)

module At (l : ℕ) (letters : isConnectedFun (4 + l) (toSusp (S₊∙ (2 + l)))) where
  private
    d = 2 + l
    X = S₊∙ d
    conn₂ = isConnectedSubtr' (suc l) 2 (sphereConnected d)
    code = L.Code X conn₂
    meridian : (x : S₊ d) (w : J.James X) → subst code (merid x) w ≡ x J.∷ w
    meridian x w = uaβ (_ , L.isEquiv∷ X conn₂ x) w

  V = typ (Ω (S₊∙ (suc d)))
  encode : V ≃ J.James X
  encode = L.ΩΣ≃J X conn₂

  abstract
    one : (x : S₊ d) → fst encode (toSusp X x) ≡ x J.∷ J.[]
    one x = substComposite code (merid x) (sym (merid (ptSn d))) J.[]
      ∙ cong (subst code (sym (merid (ptSn d)))) (meridian x J.[]
        ∙ J.unit (x J.∷ J.[]) ∙ sym (meridian (ptSn d) _))
      ∙ transport⁻Transport (cong code (merid (ptSn d))) _

  private
    i = toSusp (S₊∙ d)
    connected : isConnectedFun (2 + d) i
    connected = letters
    e = elim.isIsoPrecompose i (2 + d) (λ _ → coHomK d , T.isOfHLevelTrunc (2 + d)) connected

  u : V → coHomK d
  u = Iso.inv e T.∣_∣ₕ

  abstract
    letter : (x : S₊ d) → u (i x) ≡ T.∣ x ∣ₕ
    letter = funExt⁻ (Iso.sec e T.∣_∣ₕ)

  module On (A : AbGroup ℓ-zero) where
    private
      module O = OddJames.On A
      words : V ≡ J.James (S₊∙ d)
      words = isoToPath (equivToIso encode)
      conn : isConnected (suc d) (J.James (S₊∙ d))
      conn = subst (isConnected (suc d)) words (isConnectedPath (suc d) (sphereConnected (suc d)) _ _)

      vanish : (k r : ℕ) → isConnected (3 + r) (J.James (S₊∙ d)) → isContr (O.H d (k · d + suc r))
      vanish zero r c = S.∣ (λ _ → pt (EM∙ A (suc r))) ∣₂ ,
        coHomPointedElim {G = A} r J.[] (λ _ → S.squash₂ _ _) λ f e →
          cong S.∣_∣₂ (funExt λ w → sym e ∙ cong (T.rec (hLevelEM A (suc r)) f)
            (isContr→isProp c T.∣ J.[] ∣ₕ T.∣ w ∣ₕ))
      vanish (suc k) r c = subst (λ n → isContr (O.H d n)) (+-assoc d (k · d) (suc r))
        (O.shift (suc l) (k · d + suc r) (vanish k r c))

    H : ℕ → Type₀
    H n = S.∥ (V → EM A n) ∥₂

    abstract
      away : (k r m : ℕ) → m + (3 + r) ≡ (suc d) → isContr (H (k · d + suc r))
      away k r m p = subst (λ Z → isContr S.∥ (Z → EM A (k · d + suc r)) ∥₂)
        (sym words) (vanish k r (isConnectedSubtr (3 + r) m (subst (λ n → isConnected n (J.James (S₊∙ d))) (sym p) conn)))

      first : Coordinates d u (EM∙ A d)
      first = BottomCoordinate.On.At.read (suc l) A i connected u letter
