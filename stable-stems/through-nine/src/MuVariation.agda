{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuVariation where

-- Changing the right nullhomotopy translates a Toda value by the
-- corresponding postcomposition. The converse realizes every translate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; assoc; rUnit; lUnit; rCancel)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; ΩSuspAdjointIso)
import Cubical.HITs.Truncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
open import Cubical.Homotopy.Group.Base using (∙Π; ·π')
import HigherStems.TodaNullVariation as V
import HigherStems.Toda as Toda

module Right {n : ℕ} {B C : Pointed₀} {D : Type₀}
  (f : typ C → D) (g : B →∙ C) (h : S₊∙ (suc n) →∙ B)
  (connected : isConnected 3 D) where

  private
    X = S₊∙ (suc n)
    Y = S₊∙ (suc (suc n))
    Z : Pointed₀
    Z = D , f (pt C)
    F : C →∙ Z
    F = f , refl
    module A = V.Adjunct X C
    module J = Iso (ΩSuspAdjointIso {A = X} {B = Z})
  module K = Toda.Bracket F g h

  module At (p : K.LeftNull) (q : K.RightNull) (r : const∙ X C ≡ const∙ X C) where
    private
      u = K.loop p q
      v : typ X → typ (Ω Z)
      v a = cong f (λ i → fst (r i) a)

      append : (a : typ X) → K.loop p (q ∙ r) a ≡ u a ∙ v a
      append a = cong (l ∙_) (sym (rUnit _)
        ∙ cong (cong f) (cong-∙ (λ t → fst t a) q r)
        ∙ cong-∙ f (λ i → fst (q i) a) (λ i → fst (r i) a))
        ∙ assoc l m (v a) ∙ cong (λ z → (l ∙ z) ∙ v a) (rUnit m)
        where
        l = sym (λ i → fst (p i) (fst h a))
        m = cong f (λ i → fst (q i) a)

      stage : u (pt X) ≡ refl → v (pt X) ≡ refl →
        K.representative p (q ∙ r) ≡ ∙Π (K.representative p q) (F ∘∙ A.map r)
      stage a b = ΣPathP (funExt eq , refl) ∙ cong₂ ∙Π first second
        where
        s : X →∙ Ω Z
        s = u , a
        t : X →∙ Ω Z
        t = v , b
        first : J.fun s ≡ K.representative p q
        first = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)
        second : J.fun t ≡ F ∘∙ A.map r
        second = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , rUnit refl)
        eq : (y : typ Y) → fst (K.representative p (q ∙ r)) y ≡ fst (∙Π (J.fun s) (J.fun t)) y
        eq north = refl
        eq south = refl
        eq (merid x i) j = (append x ∙ cong₂ _∙_
          (cong (λ w → fst w x) (sym (J.ret s)))
          (cong (λ w → fst w x) (sym (J.ret t)))) j i

    abstract
      translate : K.value (p , q ∙ r) ≡ ·π' (suc n) (K.value (p , q)) ∣ F ∘∙ A.map r ∣₂
      translate = T.rec (ST.squash₂ _ _) (λ a → T.rec (ST.squash₂ _ _) (λ b →
        cong ∣_∣₂ (stage a b)) (fst (null (v (pt X))))) (fst (null (u (pt X))))
        where
        null : (z : typ (Ω Z)) → isConnected 1 (z ≡ refl)
        null = λ z → isConnectedPath 1 (isConnectedPath 2 connected (pt Z) (pt Z)) z refl

  abstract
    difference : (p : K.LeftNull) (q q′ : K.RightNull) →
      K.value (p , q′) ≡ ·π' (suc n) (K.value (p , q)) ∣ F ∘∙ A.map (sym q ∙ q′) ∣₂
    difference p q q′ = cong (λ s → K.value (p , s)) (sym (assoc q (sym q) q′
        ∙ cong (_∙ q′) (rCancel q) ∙ sym (lUnit q′)))
      ∙ At.translate p q (sym q ∙ q′)

    realize : (p : K.LeftNull) (q : K.RightNull) (w : Y →∙ C) →
      K.Member (·π' (suc n) (K.value (p , q)) ∣ F ∘∙ w ∣₂)
    realize p q w = PT.∣ (p , q ∙ Iso.inv A.comparison w) ,
      At.translate p q _ ∙ cong (λ z → ·π' (suc n) (K.value (p , q)) ∣ F ∘∙ z ∣₂)
        (Iso.sec A.comparison w) ∣₁
      where import Cubical.HITs.PropositionalTruncation as PT
