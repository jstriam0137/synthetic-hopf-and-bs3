{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ShuffleReduction where

-- Read a fourfold system as a threefold system with an intermediate
-- suspended fibre. The null in the middle comes from contracting the
-- combined inner data. Its filler is chosen before taking classes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; invSusp; suspFun; suspFun∙)
import HigherStems.TodaShuffle as Shuffle
import ShuffleFamily
import ShuffleContraction
import ShuffleCone

module For {W B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C)
  (p : f ∘∙ g ≡ const∙ _ _) where
  module N = ShuffleCone.For f g p
  module E = ShuffleFamily.At g
  module R = E.AtD.Raw f p W
  X = Susp∙ (typ W)
  Y = Susp∙ E.Z

  module Test (l : X →∙ C) (b : X →∙ D) (z : X →∙ Y)
    (c : (x : typ X) → fst b x ≡ fst f (fst l (invSusp x)))
    (e : b ≡ N.n ∘∙ z) where
    second : l ≡ const∙ _ _ → b ≡ const∙ _ _
    second t = constantPointed≡ b (funExt c
      ∙ cong (λ j x → fst f (j (invSusp x))) (cong fst t)
      ∙ funExt (λ _ → snd f))
    right : z ≡ const∙ _ _ → b ≡ const∙ _ _
    right v = e ∙ cong (N.n ∘∙_) v ∙ snd (post∘∙ X N.n)
    Good = Σ[ t ∈ (l ≡ const∙ _ _) ] Σ[ v ∈ (z ≡ const∙ _ _) ] second t ≡ right v

  module Data (a : typ W → E.V) where
    module A = R a
    z = suspFun∙ (λ w → fst (a w))
    i : (x : typ X) → fst A.hi x ≡ fst N.n (fst z x)
    i north = refl
    i south = refl
    i (merid w t) = refl
    e : A.hi ≡ N.n ∘∙ z
    e = ΣPathP (funExt i , refl)
    module V = Test A.lo A.hi z A.comparison e

  module Constant (v : E.V) where
    module A = Data (λ _ → v)
    module T = A.V

    l : (x : typ X) → fst A.A.lo x ≡ pt C
    l north i = pt C
    l south i = E.inner v (~ i)
    l (merid w j) i = E.inner v (j ∧ ~ i)

    h : (x : typ X) → fst A.z x ≡ pt Y
    h north i = north
    h south i = merid (fst v) (~ i)
    h (merid w j) i = merid (fst v) (j ∧ ~ i)

    t : A.A.lo ≡ const∙ _ _
    t = ΣPathP (funExt l , refl)

    r : A.z ≡ const∙ _ _
    r = ΣPathP (funExt h , refl)

    result : T.Good
    result = t , r , ShuffleContraction.Uniform.same {W} {D} (T.second t) (T.right r) (λ w → refl)

  abstract
    reduce : (a : typ W → E.V) → R.lo a ≡ const∙ _ _ → Data.V.Good a
    reduce a t = subst (λ u → Data.V.Good u)
      (sym (ShuffleContraction.For.contract g {W} f p a t)) (Constant.result (a (pt W)))
