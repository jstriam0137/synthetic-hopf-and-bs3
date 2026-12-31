{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProjectedBoundary where

-- A boundary in a comparison group can be read in any quotient
-- which ignores the ambiguity of its lifts. This requires neither
-- a splitting nor a choice of lifts.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.CyclicPower using (module Generated)
open import CyclicStabilization using (combine)
open import ChosenCharts using (C; _⊕_)
open import ThreeByThree using (Period)
open IsGroupHom

module Along {D A W X : Group₀} (d : GroupHom D W) (i : GroupHom A W)
  (r : GroupHom A X)
  (lifts : (v : fst D) → isInIm i (fst d v))
  (agree : (x y : fst A) → fst i x ≡ fst i y → fst r x ≡ fst r y) where
  private
    module A = GroupStr (snd A)
    module D = GroupStr (snd D)
    module W = GroupStr (snd W)
    module X = GroupStr (snd X)
    read : (w : fst W) → isInIm i w → fst X
    read w = T.rec→Set X.is-set (λ h → fst r (fst h))
      (λ a b → agree _ _ (snd a ∙ sym (snd b)))
    out : fst D → fst X
    out v = read (fst d v) (lifts v)

  abstract
    computes : (v : fst D) (x : fst A) → fst i x ≡ fst d v → out v ≡ fst r x
    computes v x p = cong (read (fst d v)) (T.squash₁ (lifts v) T.∣ x , p ∣₁)

    hom : IsGroupHom (snd D) out (snd X)
    hom = makeIsGroupHom λ u v → T.rec2 (X.is-set _ _) (λ { (x , p) (y , q) →
      computes (u D.· v) (x A.· y)
        (pres· (snd i) _ _ ∙ cong₂ W._·_ p q ∙ sym (pres· (snd d) _ _))
        ∙ pres· (snd r) _ _
        ∙ cong₂ X._·_ (sym (computes u x p)) (sym (computes v y q)) }) (lifts u) (lifts v)

  boundary : GroupHom D X
  boundary = out , hom

  abstract
    cover : (x : fst A) → isInIm d (fst i x) → isInIm boundary (fst r x)
    cover x = T.map (λ { (v , t) → v , computes v x (sym t) })

-- If only the image matters, a cyclic summand may be replaced
-- by any cycle of sufficient period, leaving the rest untouched.
module Shorten {A X : Group₀} (n m : ℕ) (c : Comm X)
  (f : GroupHom (C (suc n) ⊕ A) X) where
  private
    module B = GroupStr (snd (C (suc n)))
    module A = GroupStr (snd A)
    module Y = GroupStr (snd (C (suc (suc m))))
    module X = GroupStr (snd X)
    module N = Chart n (C (suc n)) idGroupEquiv
    module M = Chart (suc m) (C (suc (suc m))) idGroupEquiv
    first : GroupHom (C (suc n)) X
    first = compGroupHom ((λ a → a , A.1g) , makeIsGroupHom
      (λ x y → ≡-× refl (sym (A.·IdR _)))) f
    tail : GroupHom A X
    tail = compGroupHom ((λ a → B.1g , a) , makeIsGroupHom
      (λ x y → ≡-× (sym (B.·IdR _)) refl)) f

  x = fst first N.generator

  module At (period : Period (suc (suc m)) X x) where
    private module P = Generated X x (suc m) period
    reduced = combine c P.hom tail

    abstract
      same : (k : ℕ) → fst P.hom (pos k ℤ[ C (suc (suc m)) ]· M.generator) ≡ pos k ℤ[ X ]· x
      same k = homPresℤ· P.hom M.generator (pos k) ∙ cong (pos k ℤ[ X ]·_) base
        where
        base : fst P.hom M.generator ≡ x
        base = X.·IdR x

      cover : (z : fst X) → isInIm f z → isInIm reduced z
      cover z = T.map (λ { ((a , b) , t) →
        (pos (fst a) ℤ[ C (suc (suc m)) ]· M.generator , b) ,
        cong (X._· fst tail b) (same (fst a) ∙ sym (homPresℤ· first N.generator (pos (fst a)))
          ∙ cong (fst first) (N.generates a))
        ∙ sym (pres· (snd f) (a , A.1g) (B.1g , b))
        ∙ cong (fst f) (≡-× (B.·IdR a) (A.·IdL b)) ∙ t })
