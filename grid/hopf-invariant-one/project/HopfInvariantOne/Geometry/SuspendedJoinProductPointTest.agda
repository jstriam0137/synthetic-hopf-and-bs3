{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SuspendedJoinProductPointTest where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (assoc; lCancel; lUnit; rUnit; rCancel)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.HITs.Pushout.Base as PO
import Cubical.HITs.Join.Base as Join
import HopfInvariantOne.Serre.RelativeProductAdjointComparison as Adj

-- The genuine suspended join only uses the product-point part of
-- the strict pushout. Its edge comparison is transported along the
-- actual two input fiber paths by J2, including the seam at reflexivity.
module At (X Y : Pointed₀) {A B : Type₀} (f : typ X → A) (g : typ Y → B) where
  module J = Adj.Construction X Y f g using (module J; module N; actual; actual-projection; simple-join)
  private P = J.N.P
  left : typ X → B → typ P
  left = λ (x : typ X) (b : B) → PO.inl (PO.inr (x , b))
  right : A → typ Y → typ P
  right = λ (a : A) (y : typ Y) → PO.inr (PO.inr (a , y))
  core : (x : typ X) (y : typ Y) → Path (typ P) (left x (g y)) (right (f x) y)
  core x y = PO.push (PO.inr (x , y))
  module Along (Z : Pointed₀) (s t : P →∙ Z)
    (l : (x : typ X) (b : B) → s .fst (left x b) ≡ t .fst (left x b))
    (r : (a : A) (y : typ Y) → s .fst (right a y) ≡ t .fst (right a y)) where
    GlueTest = (x : typ X) (y : typ Y) →
      PathP (λ i → s .fst (core x y i) ≡ t .fst (core x y i)) (l x (g y)) (r (f x) y)
    module From (glue : GlueTest) where
      private
        edge : (x : typ X) (y : typ Y) (a : A) (p : f x ≡ a) (b : B) (q : g y ≡ b)
          → PathP (λ k → s .fst (J.J.join-glue x y a p b q k .fst) ≡ t .fst (J.J.join-glue x y a p b q k .fst))
              (l x b) (r a y)
        edge x y a p b q = J2 {P = λ _ _ → B} {d = λ _ _ → g y}
          (λ a p b q → PathP (λ k → s .fst (J.J.join-glue x y a p b q k .fst) ≡ t .fst (J.J.join-glue x y a p b q k .fst))
            (l x b) (r a y))
          (subst (λ e → PathP (λ k → s .fst (e k) ≡ t .fst (e k)) (l x (g y)) (r (f x) y))
            (sym (cong (cong fst) (J.J.join-glue-refl x y))) (glue x y)) p q
        raw : (v : typ (Join.join∙ J.N.F J.N.G)) → s .fst (J.simple-join .fst v) ≡ t .fst (J.simple-join .fst v)
        raw (Join.inl x) = l (x .fst) (g (pt Y))
        raw (Join.inr y) = r (f (pt X)) (y .fst)
        raw (Join.push x y i) = edge (x .fst) (y .fst) (f (pt X)) (x .snd) (g (pt Y)) (y .snd) i
      compares : ∀ v → s .fst (J.actual .fst v) ≡ t .fst (J.actual .fst v)
      compares v = cong (λ h → s .fst (h .fst v)) J.actual-projection ∙ raw (J.J.suspension-smash-join .fst .fst v)
        ∙ sym (cong (λ h → t .fst (h .fst v)) J.actual-projection)
      null : (∀ v → s .fst (J.actual .fst v) ≡ pt Z) → t ∘∙ J.actual ≡ const∙ _ Z
      null q = constantPointed≡ (t ∘∙ J.actual) (funExt λ v → sym (compares v) ∙ q v)
