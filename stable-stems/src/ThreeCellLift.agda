{-# OPTIONS --safe --cubical --guardedness #-}
module ThreeCellLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; north; south; merid; toSuspPointed)
import Cubical.HITs.Pushout.Base as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isMono)
open import JamesLowDimension using (Dimension; dim-sphere)

private
  mere : {n : ℕ} {Z : Type₀} → isConnected (suc n) Z → PT.∥ Z ∥₁
  mere {n} c = Tr.rec PT.squash₁ PT.∣_∣₁ (fst (isConnectedSubtr' n 1 c))

  dim-susp : {n : ℕ} {A : Type₀} → Dimension n A → Dimension (suc n) (Susp A)
  dim-susp {n} {A} dim F con = PT.rec2 PT.squash₁ select (mere (con north)) (mere (con south))
    where
    select : (u : F north) (v : F south) → PT.∥ ((z : Susp A) → F z) ∥₁
    select u v = PT.map glue (dim (λ x → PathP (λ i → F (merid x i)) u v)
      (λ x → isConnectedPathP (suc n) (con south) u v))
      where
      glue : ((x : A) → PathP (λ i → F (merid x i)) u v) → (z : Susp A) → F z
      glue h north = u
      glue h south = v
      glue h (merid x i) = h x i

module Cells (a : S₊ 3 → S₊ 2) where
  middle = P.cofib a

  dimension-four : Dimension 4 middle
  dimension-four F con = PT.rec2 PT.squash₁ select (mere (con (P.inl tt)))
    (dim-sphere (λ x → F (P.inr x)) (λ x → isConnectedSubtr 3 2 (con (P.inr x))))
    where
    select : (v : F (P.inl tt)) (u : (x : S₊ 2) → F (P.inr x)) → PT.∥ ((z : middle) → F z) ∥₁
    select v u = PT.map glue (dim-susp dim-sphere
      (λ t → PathP (λ i → F (P.push t i)) v (u (a t)))
      (λ t → isConnectedPathP 4 (con (P.inr (a t))) v (u (a t))))
      where
      glue : ((t : S₊ 3) → PathP (λ i → F (P.push t i)) v (u (a t))) → (z : middle) → F z
      glue h (P.inl tt) = v
      glue h (P.inr x) = u x
      glue h (P.push t i) = h t i

  module Top (b : S₊ 5 → middle) (A B : Pointed₀) (g : A →∙ B)
    (conn : isConnectedFun 5 (fst g)) (connA : isConnected 2 (typ A))
    (homB : isHomogeneous B) (mono : isMono (π'∘∙Hom 4 g)) where

    space = P.cofib b

    -- Restore just the restriction on the four-skeleton. There is no
    -- demand to lift the interior of the top disk through g.
    desuspend : (f : space → typ B) →
      PT.∥ Σ[ h ∈ (space → typ A) ] ((z : middle) → fst g (h (P.inr z)) ≡ f (P.inr z)) ∥₁
    desuspend f = PT.rec PT.squash₁ attach
      (dimension-four (λ z → fiber (fst g) (f (P.inr z))) (λ z → conn (f (P.inr z))))
      where
      attach : ((z : middle) → fiber (fst g) (f (P.inr z))) → _
      attach section = PT.rec PT.squash₁ basepoint
        (mere (isConnectedPath 1 connA (w (ptSn 5)) (pt A)))
        where
        w : S₊ 5 → typ A
        w s = fst (section (b s))

        basepoint : w (ptSn 5) ≡ pt A → _
        basepoint q = PT.map extend (Iso.fun ST.PathIdTrunc₀Iso
          (mono {x = ST.∣ w , q ∣₂} {y = ST.∣ const∙ (S₊∙ 5) A ∣₂}
            (cong ST.∣_∣₂ (→∙Homogeneous≡ homB (funExt λ s →
              snd (section (b s)) ∙ sym (cong f (P.push s))
              ∙ cong f (P.push (ptSn 5)) ∙ sym (snd (section (b (ptSn 5))))
              ∙ cong (fst g) q)) )))
          where
          extend : (w , q) ≡ const∙ (S₊∙ 5) A →
            Σ[ h ∈ (space → typ A) ] ((z : middle) → fst g (h (P.inr z)) ≡ f (P.inr z))
          extend p = h , λ z → snd (section z)
            where
            h : space → typ A
            h (P.inl tt) = pt A
            h (P.inr z) = fst (section z)
            h (P.push s i) = fst (p (~ i)) s

module DoubleUnit where
  u = toSuspPointed (S₊∙ 3)
  v = toSuspPointed (S₊∙ 4)
  g = Ω→ (Ω→ v ∘∙ u)

  connected : isConnectedFun 5 (fst g)
  connected = isConnectedΩ→ 5 (Ω→ v ∘∙ u) (isConnectedComp (fst (Ω→ v)) (fst u) 6
    (isConnectedΩ→ 6 v (isConnectedFunSubtr 7 1 (fst v) (isConnectedσ 3 (sphereConnected 4))))
    (isConnectedσ 2 (sphereConnected 3)))

  source-connected : isConnected 2 (typ (Ω (S₊∙ 3)))
  source-connected = isConnectedPath 2 (isConnectedSubtr 3 1 (sphereConnected 3)) _ _

  target-homogeneous : isHomogeneous (Ω (Ω (Ω (S₊∙ 5))))
  target-homogeneous = isHomogeneousPath _ _
