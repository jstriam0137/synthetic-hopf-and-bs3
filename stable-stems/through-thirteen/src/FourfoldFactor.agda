{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourfoldFactor where

-- The first cofiber receives the suspended fibre of g. Attaching
-- another cone along the induced map from ΣA realizes the bracket
-- value, with positive double suspension at the top.
open import Cubical.Foundations.Prelude hiding (J; lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; suspFun∙)
import Cubical.HITs.SetTruncation as ST
import HigherStems.TodaShuffle as Shuffle
import ShuffleBridge
import ShuffleWords
import FourfoldToda
import FourfoldInnerVariation
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import TripleConeFactor
open ST using (∣_∣₂)

module For {W A B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) (k : W →∙ A)
  (p : f ∘∙ g ≡ const∙ _ _) (q : g ∘∙ h ≡ const∙ _ _) (r : h ∘∙ k ≡ const∙ _ _) where
  module G = ShuffleBridge.For f g h k p q r
  module S = Shuffle.For f g h k
  module F = FourfoldToda.Bracket f g h k
  module N = G.N
  module Word = ShuffleWords.Right N.j N.u N.n N.factor
  module Read = ShuffleWords.Read {G.X} {D}
  X = G.X
  Y = Susp∙ (typ A)
  K = suspFun∙ (fst k)
  M = suspFun∙ G.m
  J = N.j ∘∙ M
  outer = S.Outer.representative p q
  inner = S.Inner.representative q r

  private
    top : (x : typ Y) → fst outer x ≡ fst N.n (fst M x)
    top north = refl
    top south = refl
    top (merid w i) = refl

    bot : (x : typ X) → fst G.z x ≡ fst M (fst K x)
    bot north = refl
    bot south = refl
    bot (merid w i) = refl

    agrees : (x : typ X) → top (fst K x) ≡ G.align x ∙ cong (fst N.n) (bot x)
    agrees north = rUnit refl
    agrees south = rUnit refl
    agrees (merid w i) = rUnit refl

  high : outer ≡ N.n ∘∙ M
  high = ΣPathP (funExt top , rUnit refl)
  private
    low : G.z ≡ M ∘∙ K
    low = ΣPathP (funExt bot , rUnit refl)

  module ForPaths (s : outer ≡ const∙ _ _) (v : G.z ≡ const∙ _ _) where
    left : N.u ∘∙ J ≡ const∙ _ _
    left = sym (cong (_∘∙ M) N.factor ∙ ∘∙-assoc N.u N.j M) ∙ sym high ∙ s
    right : J ∘∙ K ≡ const∙ _ _
    right = ∘∙-assoc N.j M K ∙ cong (N.j ∘∙_) (sym low ∙ v) ∙ snd (post∘∙ X N.j)
    module Cone = TripleConeFactor.For N.u J K left right
    first : G.b ≡ const∙ _ _
    first = cong (_∘∙ K) s ∙ ΣPathP (refl , sym (rUnit refl))

    module At (x : typ X) where
      y = fst K x
      ev : (X →∙ D) → typ D
      ev w = fst w x
      at : (Y →∙ D) → typ D
      at w = fst w y
      lower : (X →∙ Susp∙ N.Z) → Susp N.Z
      lower w = fst w x
      image : (X →∙ PointedArrow.Cofiber g) → typ (PointedArrow.Cofiber g)
      image w = fst w x
      abstract
        original : cong ev (sym first ∙ G.right v)
          ≡ sym (cong at s) ∙ G.align x ∙ cong (fst N.n) (cong lower v) ∙ snd N.n
        original = cong-∙ ev (sym first) (G.right v)
          ∙ cong₂ _∙_ (cong sym (cong-∙ ev (cong (_∘∙ K) s) (ΣPathP (refl , sym (rUnit refl)))
            ∙ sym (rUnit _)))
            (cong-∙ ev G.e (cong (N.n ∘∙_) v ∙ snd (post∘∙ X N.n))
             ∙ cong (G.align x ∙_) (cong-∙ ev (cong (N.n ∘∙_) v) (snd (post∘∙ X N.n))))

        first-eval : cong at left ≡ sym (λ i → fst (N.factor i) (fst M y)) ∙ sym (top y) ∙ cong at s
        first-eval = cong-∙ at (sym (cong (_∘∙ M) N.factor ∙ ∘∙-assoc N.u N.j M)) (sym high ∙ s)
          ∙ cong₂ _∙_ (cong sym (cong-∙ at (cong (_∘∙ M) N.factor) (∘∙-assoc N.u N.j M)
            ∙ sym (rUnit _))) (cong-∙ at (sym high) s)

        last-eval : cong image right ≡ cong (fst N.j) (sym (bot x) ∙ cong lower v) ∙ snd N.j
        last-eval = cong-∙ image (∘∙-assoc N.j M K) (cong (N.j ∘∙_) (sym low ∙ v) ∙ snd (post∘∙ X N.j))
          ∙ sym (lUnit _) ∙ cong-∙ image (cong (N.j ∘∙_) (sym low ∙ v)) (snd (post∘∙ X N.j))
          ∙ cong (_∙ snd N.j) (cong (cong (fst N.j)) (cong-∙ lower (sym low) v))

        updated : cong ev (sym Cone.left ∙ Cone.right)
          ≡ sym (cong at left) ∙ cong (fst N.u) (cong image right) ∙ snd N.u
        updated = cong-∙ ev (sym Cone.left) Cone.right
          ∙ cong₂ _∙_ (cong sym (cong-∙ ev (cong (_∘∙ K) left) (ΣPathP (refl , sym (rUnit refl)))
            ∙ sym (rUnit _)))
            (cong-∙ ev (∘∙-assoc N.u J K) (cong (N.u ∘∙_) right ∙ snd (post∘∙ X N.u))
              ∙ sym (lUnit _) ∙ cong-∙ ev (cong (N.u ∘∙_) right) (snd (post∘∙ X N.u)))

        same : cong ev (sym first ∙ G.right v) ≡ cong ev (sym Cone.left ∙ Cone.right)
        same = original ∙ Word.splice (cong at s) (top y) (G.align x) (cong lower v) (bot x) (agrees x)
          ∙ sym (updated ∙ cong₂ _∙_ (cong sym first-eval)
              (cong (_∙ snd N.u) (cong (cong (fst N.u)) last-eval)))

    abstract
      factor : (t : inner ≡ const∙ _ _) → S.vanishing p q r t ≡ G.right v →
        F.representative (p , q , r , s , t) ≡ Cone.U ∘∙ Cone.a
      factor t e = cong (λ z → Read.L.map (sym first ∙ z)) e
        ∙ Read.loops (sym first ∙ G.right v) (sym Cone.left ∙ Cone.right) At.same
        ∙ Cone.factor

  module At (s : outer ≡ const∙ _ _) (t : inner ≡ const∙ _ _) where
    v = fst (snd (G.result t))
    module P = ForPaths s v
    open P.Cone public using (U; a; projects; collapse)
    private module I = FourfoldInnerVariation.For.At f g h k p q r s
    abstract
      factor : ((w : Susp∙ (typ X) →∙ C) → ∣ f ∘∙ w ∣₂ ≡ ∣ const∙ _ _ ∣₂) →
        F.value (p , q , r , s , t) ≡ ∣ U ∘∙ a ∣₂
      factor zero = I.independent t (fst (G.result t)) zero
        ∙ cong ∣_∣₂ (P.factor (fst (G.result t)) (snd (snd (G.result t))))
