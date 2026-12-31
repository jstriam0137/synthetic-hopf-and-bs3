{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module GeneratedRange where

-- Compare a finite model of a fibre with a family of cohomology columns.
-- Above the dimension of the model its comparison is automatic. Below
-- that dimension connectivity identifies its columns with the global ones.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.Foundations.Pointed
open import Cubical.Functions.Embedding
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1; isHomogeneousEM; isConnectedEM)
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension)
open import FibreCohomology using (pull; assemble)
open import FibrewiseEmbedding using (descend; sections)
open import GeneratedColumns using (Loop; module Read; module For)

private
  set-map : {X Y : Type₀} (f : X → Y) → isEquiv f → isEquiv (S.map f)
  set-map f e = isoToIsEquiv (S.setTruncIso (equivToIso (f , e)))

  dependent : {X Y : Type₀} (j : X → Y) (P : Y → Type₀)
    → ((y : Y) → P y) → ((x : X) → P (j x))
  dependent j P s x = s (j x)

  high : (d : ℕ) (A : AbGroup ℓ-zero) (n : ℕ) {X : Type₀} → Dimension ℓ-zero (suc d) X →
    isContr S.∥ (X → EM A (suc (suc (d + n)))) ∥₂
  high d A n m = S.∣ (λ _ → 0ₖ (suc (suc (d + n)))) ∣₂ , S.elim (λ _ → S.isSetPathImplicit) λ g →
    PT.rec (S.squash₂ _ _) (λ e → cong S.∣_∣₂ (funExt e))
      (m (λ x → 0ₖ (suc (suc (d + n))) ≡ g x) (λ x → isConnectedSubtr' n (suc (suc d))
        (isConnectedPath (suc (suc (d + n))) (isConnectedEM {G' = A} (suc (suc (d + n)))) _ _)))

  module At {X Y Z : Type₀} (j : X → Y) (A : AbGroup ℓ-zero) (n : ℕ)
    (i : Z → Y → EM A (suc n)) (z : Z)
    (e : isEmbedding i) (f : isEmbedding (pull j (EM A (suc n)) ∘ i)) where
    private
      r = pull j (EM A (suc n))
      base = i z
      move : (λ (_ : Y) → typ (Ω (EM∙ A (suc n)))) ≡ (λ y → base y ≡ base y)
      move = funExt λ y → cong (λ W → typ (Ω W)) (isHomogeneousEM {G = A} (suc n) (base y))

      loop-equivalence : isEquiv (dependent j (λ y → base y ≡ base y))
      loop-equivalence = isoToIsEquiv (compIso start (compIso middle end))
        where
        start : Iso ((y : Y) → base y ≡ base y) (base ≡ base)
        start = iso funExt funExt⁻ (λ _ → refl) (λ _ → refl)
        middle : Iso (base ≡ base) (r base ≡ r base)
        middle = equivToIso (cong r , rCancelIsEquiv (cong r) (cong i) (f z z) (e z z))
        end : Iso (r base ≡ r base) ((x : X) → base (j x) ≡ base (j x))
        end = iso funExt⁻ funExt (λ _ → refl) (λ _ → refl)

    abstract
      restriction : isEquiv (pull j (EM A n))
      restriction = subst (λ W → isEquiv (pull j W)) (sym (isoToPath (Iso-EM-ΩEM+1 {G = A} n)))
        (subst (λ P → isEquiv (dependent j P)) (sym move) loop-equivalence)

module On (d : ℕ) {U V Ix M : Type₀} (word : U → Loop Ix) (h : U → V) (v : V)
  (j : M → fiber h v) (c : isConnected (3 + d) V) (k : isConnectedFun (3 + d) (fst ∘ j))
  (dm : Dimension ℓ-zero (suc d) M) (di : Dimension ℓ-zero (suc d) Ix) (A : AbGroup ℓ-zero) where
  private
    module B = For word h
    module C = B.On A
  private
    module L = For (word ∘ fst ∘ j) (λ _ → tt)
    module D = L.On A

    abstract
      low : (n : ℕ) → isOfHLevel (3 + d) (EM A n) → isEquiv (C.column n) → isEquiv (D.column n)
      low n level e = subst isEquiv law (snd (compEquiv (compEquiv (S.map send , set-map send (isoToIsEquiv ext))
        (C.column n , e)) (S.map p , set-map p
          (elim.isEquivPrecompose (fst ∘ j) (3 + d) (λ _ → EM A n , level) k))))
        where
        p : (U → EM A n) → M → EM A n
        p = pull (fst ∘ j) (EM A n)
        send : (Unit → Ix → EM A n) → V → Ix → EM A n
        send t w = t tt
        law : S.map p ∘ C.column n ∘ S.map send ≡ D.column n
        law = funExt (S.elim (λ _ → S.isSetPathImplicit) λ _ → refl)
        ext : Iso (Unit → Ix → EM A n) (V → Ix → EM A n)
        Iso.fun ext = send
        Iso.inv ext t _ = t v
        Iso.ret ext t = refl
        Iso.sec ext t = funExt λ w → cong (T.rec (isOfHLevelΠ (3 + d) (λ _ → level)) t)
          (isContr→isProp c T.∣ v ∣ₕ T.∣ w ∣ₕ)

      rest : (n : ℕ) → isEquiv (D.column (suc (suc (d + n))))
      rest n = isoToIsEquiv (iso (D.column (suc (suc (d + n)))) (λ _ → fst z)
        (λ _ → isContr→isProp (high d A n dm) _ _) (snd z))
        where
        unit : Iso (Ix → EM A (suc (suc (d + n)))) (Unit → Ix → EM A (suc (suc (d + n))))
        unit = iso (λ g _ → g) (λ f → f tt) (λ _ → refl) (λ _ → refl)
        z : isContr S.∥ (Unit → Ix → EM A (suc (suc (d + n)))) ∥₂
        z = isOfHLevelRetractFromIso 0 (invIso (S.setTruncIso unit)) (high d A n di)

      level : (n r : ℕ) → r + n ≡ suc d → isOfHLevel (3 + d) (EM A n)
      level n r e = subst (λ m → isOfHLevel m (EM A n))
        (+-suc r (suc n) ∙ cong suc (+-suc r n) ∙ cong (2 +_) e)
        (isOfHLevelPlus r (hLevelEM A n))

      range : (n r : ℕ) → r + n ≡ suc d → C.Below n → D.Below n
      range zero r e q = low 0 (level 0 r e) q
      range (suc n) r e (p , q) = range n (suc r) (sym (+-suc r n) ∙ e) p ,
        low (suc n) (level (suc n) r e) q

      below : (n : ℕ) → C.Below (suc (d + n)) → D.Below (suc (d + n))
      below zero p = range _ 0 (cong suc (Cubical.Data.Nat.+-zero d)) p
      below (suc n) p = subst D.Below (sym eq)
        (below n (fst (subst C.Below eq p)) , rest n)
        where
        eq : suc (d + suc n) ≡ suc (suc (d + n))
        eq = cong suc (+-suc d n)

    module Stage (n : ℕ) where
      Y = EM A n
      extend : (Ix → Y) → fiber h v → Y
      extend t z = Read.evaluate A n t (word (fst z))

      local : isEmbedding (B.compare A n) → isEmbedding extend
      local test = descend (suc n) {X = V} {A = Ix → Y} {B = H}
        (isConnectedSubtr' d 3 c)
        (isOfHLevelΠ (suc (suc n)) (λ _ → hLevelEM A n))
        (λ v → isOfHLevelΠ (suc (suc n)) (λ _ → hLevelEM A n))
        g (lCancelEmbedding (Iso.fun iso₁) (sections g) test (iso→isEmbedding iso₁)) v
        where
        H = λ v → fiber h v → Y
        g : (v : V) → (Ix → Y) → H v
        g v t z = Read.evaluate A n t (word (fst z))
        iso₁ = assemble {Y = Y} h

      model : isEmbedding (L.compare A n) → isEmbedding (pull j Y ∘ extend)
      model e = isEmbedding-∘ {f = L.compare A n} {h = λ t _ → t} e
        (isEquiv→isEmbedding (isoToIsEquiv (iso (λ t _ → t) (λ f → f tt) (λ _ → refl) (λ _ → refl))))

  abstract
    restriction : (n : ℕ) → C.Below (suc (d + n)) → isEquiv (pull j (EM A (d + n)))
    restriction n q = At.restriction j A (d + n) (Stage.extend (suc (d + n)))
      (λ _ → 0ₖ (suc (d + n))) (Stage.local (suc (d + n)) (C.embedding (suc (d + n)) q))
      (Stage.model (suc (d + n)) (D.embedding (suc (d + n)) (below n q)))
