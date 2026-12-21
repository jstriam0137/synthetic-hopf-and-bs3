{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ShuffleBridge where

-- Specialize the free family back to the actual shuffle. Comparisons
-- are made on both poles and on every meridian before applying funExt.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; invSusp; suspFun∙)
import HigherStems.TodaShuffle as Shuffle
import ShuffleReduction

module For {W A B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) (k : W →∙ A)
  (p : f ∘∙ g ≡ const∙ _ _) (q : g ∘∙ h ≡ const∙ _ _) (r : h ∘∙ k ≡ const∙ _ _) where
  module S = Shuffle.For f g h k
  module M = ShuffleReduction.For {W} f g p
  module N = M.N
  X = M.X
  m : typ A → N.Z
  m x = fst h x , λ i → fst (q i) x
  a : typ W → M.E.V
  a w = m (fst k w) , λ i → fst (r i) w
  module V = M.Data a
  z = V.z
  l = S.Inner.representative q r
  b = S.Outer.representative p q ∘∙ suspFun∙ (fst k)

  align : (x : typ X) → fst b x ≡ fst N.n (fst z x)
  align north = refl
  align south = refl
  align (merid w i) = refl

  e : b ≡ N.n ∘∙ z
  e = ΣPathP (funExt align , refl)

  private
    bl : (x : typ X) → fst V.A.lo x ≡ fst l x
    bl north = refl
    bl south = refl
    bl (merid w i) = refl
    bh : (x : typ X) → fst V.A.hi x ≡ fst b x
    bh north = refl
    bh south = refl
    bh (merid w i) = refl

    L : V.A.lo ≡ l
    L = ΣPathP (funExt bl , refl)
    H : V.A.hi ≡ b
    H = ΣPathP (funExt bh , refl)
    eq : (x : typ X) → PathP (λ i → fst (H i) x ≡ fst N.n (fst z x)) (V.i x) (align x)
    eq north = refl
    eq south = refl
    eq (merid w j) = refl
    E : PathP (λ i → H i ≡ N.n ∘∙ z) V.e e
    E i = ΣPathP (funExt (λ x → eq x i) , refl)

  right : z ≡ const∙ _ _ → b ≡ const∙ _ _
  right v = e ∙ cong (N.n ∘∙_) v ∙ snd (post∘∙ X N.n)
  Result = Σ[ t ∈ (l ≡ const∙ _ _) ] Σ[ v ∈ (z ≡ const∙ _ _) ]
    S.vanishing p q r t ≡ right v

  private
    Compare = (x : typ X) → fst b x ≡ fst f (fst l (invSusp x))
    step : (c : Compare) → (t : l ≡ const∙ _ _) → b ≡ const∙ _ _
    step c = M.Test.second l b z c e

    module Given (c : Compare)
      (is-shuffle : (t : l ≡ const∙ _ _) → S.vanishing p q r t ≡ step c t)
      (match-c : (x : typ X) → PathP (λ i → fst (H i) x ≡ fst f (fst (L i) (invSusp x)))
        (V.A.comparison x) (c x)) where
      result : l ≡ const∙ _ _ → Result
      result t = read (transport (λ i → M.Test.Good (L i) (H i) z
        (λ x → match-c x i) (E i)) (M.reduce a (L ∙ t)))
        where
        read : M.Test.Good l b z c e → Result
        read (t , v , u) = t , v , is-shuffle t ∙ u

  abstract
    result : l ≡ const∙ _ _ → Result
    result = Given.result _ (λ t → refl)
      λ { north → refl ; south → refl ; (merid w i) → refl }
