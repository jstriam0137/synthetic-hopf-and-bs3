{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.SplitHeadTotalFields where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.HITs.Susp.Base using (north; south; merid; Susp; Susp∙)
import HopfInvariantOne.Geometry.NaturalTotalConeCollapse as Cut
import HopfInvariantOne.Geometry.CofiberCounit as C₀
import HopfInvariantOne.Continuation.SplitHeadMeridian as Head
import HopfInvariantOne.Continuation.TriangleMeridianRotation as Rotate
import HopfInvariantOne.Continuation.TriangleBoxNormalization as Box

module At {ℓ : Level} {A B C A′ B′ C′ : Pointed ℓ}
  (f : A →∙ B) (f′ : A′ →∙ B′) (g′ : A′ →∙ C′)
  (a : A →∙ A′) (b : B →∙ B′) (c : C →∙ C′) (t : A′ →∙ C)
  (ls : b ∘∙ f ≡ f′ ∘∙ a) (fac : c ∘∙ t ≡ g′) where
  module H = Head.At f f′ g′ a b c t ls fac
  module T = Cut.At a f f′ b (sym ls)
  private
    Z = Susp∙ H.W.Span
    module E = T.R.For Z
    l : (x : typ A′) → Path (typ Z) north south
    l x = merid (inr (t .fst x))
    r : (x : typ B) → Path (typ Z) north south
    r x = merid (inl x)
    k : (x : typ A) → l (a .fst x) ≡ r (f .fst x)
    k x i j = merid (push x (~ i)) j
  data₀ : T.S.For.Data Z
  data₀ = (λ _ → south) , l , r , k
  local : typ H.H.C → typ Z
  local = Iso.fun E.mapping data₀ .fst
  private
    U = cofib∙ (a .fst)
    V = cofib∙ (b .fst)
    n : typ V → typ Z
    n = E.Inner.rec (north , (λ _ → south) , r)
    w : typ V → typ Z
    w z = H.W.column (inl z)
    move : (z : typ V) → w z ≡ n z
    move (inl tt) = refl
    move (inr _) = refl
    move (push _ _) = refl
    endTrim : (u : typ U) → n (T.R.relative u) ≡ H.S.simple-l u
    endTrim (inl tt) = refl
    endTrim (inr _) = refl
    endTrim (push x s) j = n (compPath-filler (push (f .fst x)) (λ r → inr (ls r .fst x)) (~ j) s)
    trim : (u : typ U) → PathP (λ i → move (T.R.relative u) i ≡ H.S.simple-l u)
      (H.S.trim-l u) (endTrim u)
    trim (inl tt) k j = north
    trim (inr _) k j = south
    trim (push x s) k j = move (compPath-filler (push (f .fst x)) (λ r → inr (ls r .fst x)) (~ j) s) k
    module Corner (x : typ A) where
      y = f .fst x
      r′ : Path (typ V) (inl tt) (inr (b .fst y))
      r′ = push y
      e : Path (typ V) (inr (f′ .fst (a .fst x))) (inr (b .fst y))
      e i = inr (ls (~ i) .fst x)
      p = r′ ∙ sym e
      d t′ : singl (pt V)
      d = _ , p
      t′ = _ , r′
      w′ : d ≡ t′
      w′ i = e i , Box.At.chosen r′ e i
      module R = Rotate.At (typ V) (typ Z) (pt V) n
      module Vtx = T.R.Vertex x
      turned : PathP (λ j → north ≡ n (p j)) refl (l (a .fst x))
      turned = Iso.fun (Vtx.rotate n (l (a .fst x))) (k x)
      χ : (j : I) → north ≡ n (p j)
      χ j = H.upper (push x j) ∙ sym (trim (push x j) i1)
      orient : PathP (λ s → PathP (λ j → north ≡ n (p j)) (Rotate.pad refl s) (Rotate.pad (l (a .fst x)) s)) turned (λ j → χ j)
      orient = subst (λ q → PathP (λ s → PathP (λ j → north ≡ n (p j)) (Rotate.pad refl s) (q s)) turned
          (λ j → R.On.Boundary.raw d t′ w′ (l (a .fst x)) (k x) j))
        (Rotate.pad-refl (l (a .fst x))) (R.rotation d t′ w′ (l (a .fst x)) (k x))
        ▷ (λ h j → H.upper (push x j) ∙ sym (λ i → n (Box.Normalize.normalize r′ e h i j)))
    chosen-cap : (u : typ U) → north ≡ n (T.R.relative u)
    chosen-cap = E.Outer.rec n (refl , l , λ x → Corner.turned x)
    normal : (u : typ U) → chosen-cap u ≡ H.upper u ∙ sym (trim u i1)
    normal (inl tt) = Rotate.pad refl
    normal (inr y) = Rotate.pad (l y)
    normal (push x j) s = Corner.orient x s j
    compare : (u : typ U) → PathP (λ s → north ≡ move (T.R.relative u) s) (cong H.read (push u)) (chosen-cap u)
    compare u = H.cap u ◁ (λ s → H.upper u ∙ sym (trim u s)) ▷ sym (normal u)
  reads : (z : typ H.H.C) → H.read z ≡ local z
  reads (inl tt) = refl
  reads (inr z) = move z
  reads (push u j) s = compare u s j
