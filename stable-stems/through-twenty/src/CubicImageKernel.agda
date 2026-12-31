{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicImageKernel where

-- The fibre and total-space sequence of a cubic James map. A boundary
-- of exact order three on a cyclic order-nine factor cuts out its
-- triple. A uniquely 3-divisible kernel supplies the unique lift of
-- that triple of order three.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Int.Properties using (pos+)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
import Cubical.Algebra.Group.Properties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; module At)
open import StemThree.TwoPrimaryReadout using (multiply)
open import RelativeMultiple using (Divisible)
open import ThreeByThree using (send; Period; Reflects)
open import PrimeTransfer using (Reduced)
open import ChosenCharts using (C)
import CyclicPrimaryImage as Image
open IsGroupHom

abstract
  thirds : (G : Group₀) (x : fst G) → Period 3 G x → ¬ (x ≡ GroupStr.1g (snd G)) →
    (n : ℕ) → Period n G x → Σ[ k ∈ ℕ ] n ≡ k · 3
  thirds G x p nz 0 _ = 0 , refl
  thirds G x p nz 1 q = Empty.rec (nz (sym (GroupStr.·IdR (snd G) x) ∙ q))
  thirds G x p nz 2 q = Empty.rec
    (nz (sym (GroupStr.·IdR (snd G) x) ∙ cong (GroupStr._·_ (snd G) x) (sym q) ∙ p))
  thirds G x p nz (suc (suc (suc n))) q = let k , e = thirds G x p nz n r in
    suc k , cong (3 +_) e
    where
    module A = GroupStr (snd G)
    r : Period n G x
    r = sym (A.·IdL _) ∙ cong (A._· (pos n ℤ[ G ]· x)) (sym p)
      ∙ sym (distrℤ· G x (pos 3) (pos n)) ∙ cong (_ℤ[ G ]· x) (sym (pos+ 3 n)) ∙ q

module From {A X B D : Group₀} (c : Comm X) (b : Comm B)
  (f : GroupHom A X) (g : GroupHom X B) (d : GroupHom B D)
  (inj : isInjective f)
  (at-X : (x : fst X) → isInKer g x → isInIm f x)
  (zero-X : (x : fst X) → isInIm f x → isInKer g x)
  (at-B : (x : fst B) → isInKer d x → isInIm g x)
  (zero-B : (x : fst B) → isInIm g x → isInKer d x)
  (div : Divisible 3 A)
  (can : (x : fst A) → Period 3 A x → x ≡ GroupStr.1g (snd A))
  (t : fst B) (nine : Period 9 B t) (full : ¬ Period 3 B t)
  (spans : (x : fst B) → Period 9 B x → Σ[ n ∈ ℕ ] pos n ℤ[ B ]· t ≡ x)
  (third : Period 3 D (fst d t)) (live : ¬ (isInKer d t)) where
  module K = Torsion X c 3
  module A = GroupStr (snd A)
  module X = GroupStr (snd X)
  module B = GroupStr (snd B)
  triple = pos 3 ℤ[ B ]· t

  private
    abstract
      reflects : Reflects 3 g
      reflects x p e = T.rec (X.is-set _ _) (λ { (v , q) → sym q
        ∙ cong (fst f) (can v (inj _ (homPresℤ· f v (pos 3) ∙ cong (pos 3 ℤ[ X ]·_) q ∙ p)))
        ∙ pres1 (snd f) }) (at-X x e)

      mono : {x y : fst X} → Period 3 X x → Period 3 X y → fst g x ≡ fst g y → x ≡ y
      mono {x} {y} px py q = cong fst (isInjective→isMono r inject {x , px} {y , py}
        (kerGroup≡ (Torsion.scale B b 3) q))
        where
        r : GroupHom K.group (Torsion.group B b 3)
        r = At.restriction c b g 3
        inject : isInjective r
        inject z e = kerGroup≡ K.scale (reflects (fst z) (snd z) (cong fst e))

      kernel : (x : fst X) → Period 9 X x → Σ[ n ∈ ℕ ] pos n ℤ[ B ]· triple ≡ fst g x
      kernel x p = let n , u = spans (fst g x) (send {n = 9} g x p)
                       k , e = thirds D (fst d t) third live n
                         (sym (homPresℤ· d t (pos n)) ∙ cong (fst d) u ∙ zero-B _ T.∣ x , refl ∣₁)
                   in k , sym (multiply B t k 3) ∙ cong (λ j → pos j ℤ[ B ]· t) (sym e) ∙ u

    Witness = Σ[ v ∈ fst K.group ] fst g (fst v) ≡ triple

    abstract
      unique : isProp Witness
      unique (v , p) (w , q) = Σ≡Prop (λ _ → B.is-set _ _)
        (kerGroup≡ K.scale (mono (snd v) (snd w) (p ∙ sym q)))

      choose : Witness
      choose = T.rec unique (λ { (x , e) → T.rec unique
        (λ { (v , u) → T.rec unique (λ { (a , p) → adjust x e a (cong (fst f) p ∙ u) }) (div v) })
        (at-X (fst K.scale x) (homPresℤ· g x (pos 3) ∙ cong (pos 3 ℤ[ B ]·_) e
          ∙ sym (multiply B t 3 3) ∙ nine)) }) (at-B triple (homPresℤ· d t (pos 3) ∙ third))
        where
        adjust : (x : fst X) → fst g x ≡ triple → (a : fst A) → fst f (pos 3 ℤ[ A ]· a) ≡ fst K.scale x →
          Witness
        adjust x e a u = (x X.· X.inv (fst f a) ,
          pres· (snd K.scale) _ _ ∙ cong (fst K.scale x X.·_) (presinv (snd K.scale) _
            ∙ cong X.inv (sym (homPresℤ· f a (pos 3)) ∙ u)) ∙ X.·InvR _) ,
          pres· (snd g) _ _ ∙ cong₂ B._·_ e (presinv (snd g) _ ∙ cong B.inv
            (zero-X _ T.∣ a , refl ∣₁)) ∙ cong (triple B.·_) (Cubical.Algebra.Group.Properties.GroupTheory.inv1g B)
            ∙ B.·IdR _

  α = fst (fst choose)
  period : Period 3 X α
  period = snd (fst choose)
  mark : fst g α ≡ triple
  mark = snd choose

  abstract
    unique-lift : {x y : fst X} → Period 3 X x → Period 3 X y → fst g x ≡ fst g y → x ≡ y
    unique-lift = mono

    nonzero : ¬ (α ≡ X.1g)
    nonzero p = full (sym mark ∙ cong (fst g) p ∙ pres1 (snd g))

    reduced : Reduced 3 X
    reduced x p = reflects _ p (homPresℤ· g x (pos 3) ∙ cong (pos 3 ℤ[ B ]·_) (sym e)
      ∙ sym (multiply B triple 3 n) ∙ cong (λ i → pos i ℤ[ B ]· triple) (·-comm 3 n)
      ∙ multiply B triple n 3 ∙ cong (pos n ℤ[ B ]·_) (sym (multiply B t 3 3) ∙ nine)
      ∙ rUnitℤ· B (pos n))
      where
      n : ℕ
      n = fst (kernel x (multiply X x 3 3 ∙ p))
      e : pos n ℤ[ B ]· triple ≡ fst g x
      e = snd (kernel x (multiply X x 3 3 ∙ p))

    generates : (x : fst X) → Period 3 X x → Σ[ n ∈ ℕ ] pos n ℤ[ X ]· α ≡ x
    generates x p = n , mono (homPresℤ· K.scale α (pos n)
      ∙ cong (pos n ℤ[ X ]·_) period ∙ rUnitℤ· X _) p
      (homPresℤ· g α (pos n) ∙ cong (pos n ℤ[ B ]·_) mark ∙ e)
      where
      extended : Period 9 X x
      extended = multiply X x 3 3 ∙ cong (pos 3 ℤ[ X ]·_) p ∙ rUnitℤ· X _
      n : ℕ
      n = fst (kernel x extended)
      e : pos n ℤ[ B ]· triple ≡ fst g x
      e = snd (kernel x extended)

  chart : GroupEquiv (C 3) K.group
  chart = Image.Three.chart X c α period nonzero (λ x p → T.∣ generates x p ∣₁)
