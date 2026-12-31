{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveMixedPower where

-- All five terms have the same image under the first power.
-- The two normalizing factors of two cancel modulo three.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (inl)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
import StemSeven.JamesDimension
open import HighFirstPower using (W)
open import StemSeven.LineCartan using (twocube)
open import StemSeven.ReducedPower using (ThreeLaw)
open import StemSeven.CubeGenerator using (X; dimension)
open import SixfoldTest using () renaming (product to dim-prod)
open import CubeCupProduct using (cube; K; split8; switch24)
open import FourthMixedColumns using (product; row; four; terms; cycle)
open import TernaryCartan using (module C)
import HighFirstSphere as H
open PlusBis

private
  s : S₊ 24 → coHomK 24
  s a = Tr.∣ a ∣ₕ
  Y = X × X × X × X
  double : coHomK 24 → coHomK 24
  double y = y +ₖ y

  abstract
    lift-four : (f : X → K) → T.∥ ((b c d e : X) →
      fiber s (double (four (f b) (f c) (f d) (f e)))) ∥₁
    lift-four f = T.map (λ p b c d e → p (b , c , d , e)) (dimension₄
      (λ v → fiber s (g v)) (λ v → isConnectedSubtr 25 1 (connected (g v))))
      where
      dimension₄ : StemSeven.JamesDimension.Dimension 24 Y
      dimension₄ = dim-prod {m = 6} {n = 18} dimension (dim-prod {m = 6} {n = 12}
        dimension (dim-prod {m = 6} {n = 6} dimension dimension))
      g : Y → coHomK 24
      g (b , c , d , e) = double (four (f b) (f c) (f d) (f e))
      connected : isConnectedFun 26 s
      connected = elim.isConnectedPrecompose s 26
        (λ F → (λ t → Tr.elim (λ z → F z .snd) t) , λ _ → refl)

    commute : (u : coHomK 24) (v : coHomK 6) → u ⌣ₖ v ≡ v ⌣ₖ u
    commute u v = gradedComm'-⌣ₖ 24 6 u v ∙ -ₖ'-gen-inl-left 24 6 tt (inl tt) _
      ∙ cong (λ p → subst coHomK p (v ⌣ₖ u)) (isSetℕ _ _ (+'-comm 6 24) refl)
      ∙ transportRefl _

module General (R : Pointed₀) (red : coHomK 30 → pt R ≡ pt R)
  (add : (x y : coHomK 30) → red (x +ₖ y) ≡ red x ∙ red y)
  (three : (p : pt R ≡ pt R) → p ∙ (p ∙ p) ≡ refl) where
  abstract
    reduce-four : (x : coHomK 30) → red ((x +ₖ x) +ₖ (x +ₖ x)) ≡ red x
    reduce-four x = add (x +ₖ x) (x +ₖ x)
      ∙ cong (λ (p : pt R ≡ pt R) → p ∙ p) (add x x) ∙ shorten (red x)
      where
      shorten : (p : pt R ≡ pt R) → (p ∙ p) ∙ (p ∙ p) ≡ p
      shorten p = sym (Cubical.Foundations.GroupoidLaws.assoc p p (p ∙ p))
        ∙ cong (p ∙_) (three p) ∙ sym (rUnit p)

    four-times : (u : coHomK 24) (v : coHomK 6) →
      red (double u ⌣ₖ (v +ₖ v)) ≡ red (v ⌣ₖ u)
    four-times u v = cong red (rightDistr-⌣ₖ 24 6 u u (v +ₖ v)
      ∙ cong (λ (x : coHomK 30) → x +ₖ x) (leftDistr-⌣ₖ 24 6 u v v)) ∙ reduce-four (u ⌣ₖ v)
      ∙ cong red (commute u v)

  L = pt R ≡ pt R
  same : (p : L) → p ∙ (p ∙ (p ∙ (p ∙ p))) ≡ refl → p ≡ refl
  same p t = rUnit p ∙ cong (p ∙_) (sym twice) ∙ three p
    where
    twice : p ∙ p ≡ refl
    twice = cong (p ∙_) (rUnit p ∙ cong (p ∙_) (sym (three p))) ∙ t

  module Given (op : coHomK 26 → L)
    (plus : (x y : coHomK 26) → op (x +ₖ y) ≡ op x ∙ op y)
    (sphere : (a : S₊ 24) (x : K) → op (s a ⌣ₖ x) ≡ red (s a ⌣ₖ twocube x)) where
    P : K → K → K → K → K → L
    P a b c d e = red (cube (product a b c d e))
    read : (a b c d e : K) → fiber s (double (four b c d e)) →
      op (row a b c d e) ≡ P a b c d e
    read a b c d e (t , h) = cong op (switch24 a (double (four b c d e)))
      ∙ cong (λ z → op (z ⌣ₖ a)) (sym h) ∙ sphere t a ∙ cong (λ z → red (z ⌣ₖ twocube a)) h
      ∙ four-times (four b c d e) (cube a) ∙ cong red (sym (split8 a (b ⌣ₖ c ⌣ₖ d ⌣ₖ e)))

    shift : (a b c d e : K) → P b c d e a ≡ P a b c d e
    shift a b c d e = cong (λ z → red (cube z)) (sym (cycle a b c d e))

    abstract
      total : (p : L) (A B C D E : coHomK 26) →
        op A ≡ p → op B ≡ p → op C ≡ p → op D ≡ p → op E ≡ p →
        op (A +ₖ (B +ₖ (C +ₖ (D +ₖ E)))) ≡ refl → p ≡ refl
      total p A B C D E r s t u v z = same p
        (sym (plus A (B +ₖ (C +ₖ (D +ₖ E))) ∙ cong₂ _∙_ r
          (plus B (C +ₖ (D +ₖ E)) ∙ cong₂ _∙_ s
            (plus C (D +ₖ E) ∙ cong₂ _∙_ t (plus D E ∙ cong₂ _∙_ u v)))) ∙ z)

    module For (f : X → K) where
      Rows = (a b c d e : X) → op (terms (f a) (f b) (f c) (f d) (f e)) ≡ refl
      Vanish = (a b c d e : X) → P (f a) (f b) (f c) (f d) (f e) ≡ refl
      abstract
        vanishes : Rows → T.∥ Vanish ∥₁
        vanishes z = T.map solve (lift-four f)
          where
          solve : ((b c d e : X) → fiber s (double (four (f b) (f c) (f d) (f e)))) → Vanish
          solve t a b c d e = total (P A B C D E)
            (row A B C D E) (row B C D E A) (row C D E A B) (row D E A B C) (row E A B C D)
            (read A B C D E (t b c d e))
            (read B C D E A (t c d e a) ∙ s₁)
            (read C D E A B (t d e a b) ∙ s₂)
            (read D E A B C (t e a b c) ∙ s₃)
            (read E A B C D (t a b c d) ∙ shift D E A B C ∙ s₃)
            (z a b c d e)
            where
            A : K
            A = f a
            B : K
            B = f b
            C : K
            C = f c
            D : K
            D = f d
            E : K
            E = f e
            s₁ : P B C D E A ≡ P A B C D E
            s₁ = shift A B C D E
            s₂ : P C D E A B ≡ P A B C D E
            s₂ = shift B C D E A ∙ s₁
            s₃ : P D E A B C ≡ P A B C D E
            s₃ = shift C D E A B ∙ s₂

module At (h : ThreeLaw) where
  private module A = H.At h
  open General.Given W (fst H.D.op) C.D.add C.exponent A.F.op A.F.plus A.sphere public
