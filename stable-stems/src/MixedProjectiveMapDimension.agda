{-# OPTIONS --safe --cubical --guardedness #-}
module MixedProjectiveMapDimension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.S1 using (S¹; base; loop)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as T
import Cubical.HITs.Pushout as P
import SyntheticGeometry.BS3.Polar.JoinMaps as J
import SmallProjectiveDesuspension as Small

module CP = Small.CP

module At (ℓ : Level) where
  Dim : ℕ → Type₀ → Type (ℓ-suc ℓ)
  Dim n X = (F : X → Type ℓ) → ((x : X) → isConnected (suc n) (F x))
    → PT.∥ ((x : X) → F x) ∥₁

  private
    mere : {n : ℕ} {Y : Type ℓ} → isConnected (suc n) Y → PT.∥ Y ∥₁
    mere {n} c = T.rec PT.squash₁ PT.∣_∣₁ (fst (isConnectedSubtr' n 1 c))

    section-connectivity : (n : ℕ) {X : Type₀} → Dim n X → (k : ℕ) (F : X → Type ℓ) →
      ((x : X) → isConnected (k + n) (F x)) → isConnected k ((x : X) → F x)
    section-connectivity n {X} dim zero F c = isConnectedZero ((x : X) → F x)
    section-connectivity n {X} dim (suc k) F c = PT.rec isPropIsContr build
      (dim F (λ x → isConnectedSubtr (suc n) k
        (subst (λ j → isConnected j (F x)) (sym (+-suc k n)) (c x))))
      where
      build : ((x : X) → F x) → _
      build h = T.∣ h ∣ₕ , T.elim (λ _ → isOfHLevelPath (suc k) (T.isOfHLevelTrunc _) _ _)
        (λ j → Iso.inv (T.PathIdTruncIso k) (fst (isConnectedRetract k funExt⁻ funExt (λ _ → refl)
          (section-connectivity n dim k (λ x → h x ≡ j x)
            (λ x → isConnectedPath (k + n) (c x) (h x) (j x))))))

    circle-dim : Dim 1 S¹
    circle-dim F c = PT.rec PT.squash₁ at (mere (c base))
      where
      at : F base → _
      at v = PT.map glue (mere (isConnectedPathP 1 (c base) v v))
        where
        glue : PathP (λ i → F (loop i)) v v → (x : S¹) → F x
        glue p base = v
        glue p (loop i) = p i

    raise : {n : ℕ} {X : Type₀} → Dim n X → Dim (suc n) (Susp X)
    raise {n} {X} dim F c = PT.rec2 PT.squash₁ at (mere (c north)) (mere (c south))
      where
      at : (p : F north) (q : F south) → _
      at p q = PT.map glue (dim (λ x → PathP (λ i → F (merid x i)) p q)
        (λ _ → isConnectedPathP (suc n) (c south) p q))
        where
        glue : ((x : X) → PathP (λ i → F (merid x i)) p q) → (z : Susp X) → F z
        glue h north = p
        glue h south = q
        glue h (merid x i) = h x i

    along : {n : ℕ} {X Y : Type₀} → X ≃ Y → Dim n Y → Dim n X
    along e dim F c = PT.map (λ h x → subst F (retEq e x) (h (fst e x)))
      (dim (λ y → F (invEq e y)) (λ y → c (invEq e y)))

    weaken : {n : ℕ} {X : Type₀} → Dim n X → Dim (suc n) X
    weaken {n} d F c = d F (λ x → isConnectedSubtr (suc n) 1 (c x))

    cell : {n : ℕ} {A B : Type₀} (f : A → B) → Dim n A → Dim (suc n) B → Dim (suc n) (P.cofib f)
    cell {n} {A} {B} f d e F con = PT.rec2 PT.squash₁ attach (mere (con (P.inl tt)))
      (e (λ x → F (P.inr x)) (λ x → con (P.inr x)))
      where
      attach : (v : F (P.inl tt)) → (h : (z : B) → F (P.inr z)) → _
      attach v h = PT.map glue (d (λ a → PathP (λ i → F (P.push a i)) v (h (f a)))
        (λ a → isConnectedPathP (suc n) (con (P.inr (f a))) v (h (f a))))
        where
        glue : ((a : A) → PathP (λ i → F (P.push a i)) v (h (f a))) → (z : P.cofib f) → F z
        glue r (P.inl tt) = v
        glue r (P.inr z) = h z
        glue r (P.push a i) = r a i

    successor : (n : ℕ) → CP.HP (suc n) ≃ P.cofib (CP.projection n)
    successor n = compEquiv (CP.Successor.successor n) (P.symPushout (CP.projection n) (λ _ → tt))

    join₃ = compEquiv (J.map-equiv Small.circle Small.circle) (fst (joinSphereEquiv∙ 1 1))
    join₅ = compEquiv (J.map-equiv join₃ Small.circle) (fst (joinSphereEquiv∙ 3 1))
    sphere₂ : Dim 2 (S₊ 2)
    sphere₂ = raise circle-dim

    plane : Dim 4 (CP.HP 2)
    plane = along (successor 1) (cell (CP.projection 1)
      (along (compEquiv (CP.total-coordinates 1) join₃) (raise sphere₂))
      (weaken (weaken (along Small.line sphere₂))))

    space : Dim 6 (CP.HP 3)
    space = along (successor 2) (cell (CP.projection 2)
      (along (compEquiv (CP.total-coordinates 2) join₅) (raise (raise (raise sphere₂))))
      (weaken (weaken plane)))

  product : Dim 8 (CP.HP 3 × S₊ 2)
  product F c = PT.map (λ h z → h (fst z) (snd z))
    (space (λ x → (b : S₊ 2) → F (x , b))
      (λ x → section-connectivity 2 sphere₂ 7 (λ b → F (x , b)) (λ b → c (x , b))))
