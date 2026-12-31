{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DoubleAxis where

-- A central extension of Cₘ × C₂ by C₂. When the marked first lift
-- has nontrivial m-th power, the first axis doubles. Correct the
-- second lift by half the first period when its square is nontrivial.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (fin-bound; two-candidates-bound)
open import StemThree.CyclicPower using (module Generated)
open import StemThree.TwoPrimaryReadout using (multiply)
open import CyclicTests using (module Test)
open import CyclicStabilization using (module Composite; module Cyclic)
open IsGroupHom

C₂ = ℤGroup/ 2
Axes : ℕ → Group₀
Axes n = DirProd (ℤGroup/ n) C₂

module At (n d t : ℕ) (size : suc (suc n) · 2 ≡ suc (suc d)) (even : 2 · t ≡ suc (suc n))
  (j : Fin (suc (suc d))) (mid : fst j ≡ suc (suc n)) (covers : Test.Covers (suc d) j j) where
  private
    m = suc (suc n)
    N = suc (suc d)
    module V = GroupStr (snd C₂)

  module Over {G Y : Group₀} (comm : Comm G) (E : GroupHom G Y)
    (s w : fst G) (live : ¬ (w ≡ GroupStr.1g (snd G)))
    (period : pos 2 ℤ[ G ]· w ≡ GroupStr.1g (snd G))
    (top : pos m ℤ[ G ]· s ≡ w) (killed : isInKer E w)
    (kernel : (x : fst G) → isInKer E x → (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ w))
    (e : GroupEquiv (Axes m) Y) (mark : fst E s ≡ fst (fst e) (fone , fzero)) where
    private
      module A = GroupStr (snd G)
      module B = GroupStr (snd Y)
      u = fst (fst e) (fzero , fone)
      q : GroupHom (Axes m) C₂
      q = snd , makeIsGroupHom (λ _ _ → refl)
      h : GroupHom Y C₂
      h = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) q
      p = compGroupHom E h
      col = Torsion.scale G comm 2

      abstract
        outer : Bound m (Ker h)
        outer l xs = T.map (λ { (c , r) → c , λ a b v → kerGroup≡ h
          (sym (secEq (fst e) (fst (xs a))) ∙ cong (fst (fst e))
            (≡-× (r a b v) (snd (xs a) ∙ sym (snd (xs b)))) ∙ secEq (fst e) (fst (xs b))) })
          (fin-bound m l (λ a → fst (invEq (fst e) (fst (xs a)))))

        inner : Bound 2 (Ker E)
        inner = two-candidates-bound (A.1g , pres1 (snd E)) (w , killed)
          (λ { (x , z) → T.∣ Sum.map (kerGroup≡ E) (kerGroup≡ E) (kernel x z) ∣₁ })

        small : Bound N (Ker p)
        small = subst (λ k → Bound k (Ker p)) size (Composite.bound E h outer inner)

        exact : pos N ℤ[ G ]· s ≡ A.1g
        exact = cong (λ k → pos k ℤ[ G ]· s) (sym size ∙ ·-comm m 2)
          ∙ multiply G s 2 m ∙ cong (fst col) top ∙ period

        midpoint : pos (fst j) ℤ[ G ]· s ≡ w
        midpoint = cong (λ k → pos k ℤ[ G ]· s) mid ∙ top

        zero : isInKer p s
        zero = cong (fst h) mark ∙ cong snd (retEq (fst e) (fone , fzero))

      module First = Cyclic comm p (suc d) s exact zero small j covers (λ z → live (sym midpoint ∙ z))

    Marked = Σ[ c ∈ GroupEquiv (Axes N) G ]
      ((fst (fst c) (fone , fzero) ≡ s) × (fst (fst c) (j , fzero) ≡ w))

    module Section (a : fst G) (two : pos 2 ℤ[ G ]· a ≡ A.1g) (read : fst p a ≡ fone) where
      private
        module C = Generated G a 1 two
        abstract
          test : (i : Fin 2) → fst p (C.map i) ≡ i
          test = ℤ/2-elim {A = λ i → fst p (C.map i) ≡ i} (pres1 (snd p)) (cong (fst p) (A.·IdR a) ∙ read)
        module R = First.Section C.hom idGroupEquiv test

      chart : GroupEquiv (Axes N) G
      chart = R.chart

      marked : Marked
      marked = chart , (A.·IdR _ ∙ A.·IdR s) , (A.·IdR _ ∙ midpoint)

    abstract
      with-lift : (a : fst G) → fst E a ≡ u → Marked
      with-lift a projects = Sum.rec
        (λ z → Section.marked a z read)
        (λ z → Section.marked (a A.· adjust)
          (pres· (snd col) a adjust ∙ cong₂ A._·_ z corrected ∙ ww)
          (pres· (snd p) a adjust ∙ cong₂ V._·_ read invisible ∙ V.·IdR _))
        (kernel (fst col a) to-kernel)
        where
        read : fst p a ≡ fone
        read = cong (fst h) projects ∙ cong snd (retEq (fst e) (fzero , fone))
        to-kernel : isInKer E (fst col a)
        to-kernel = homPresℤ· E a (pos 2) ∙ cong (pos 2 ℤ[ Y ]·_) projects
          ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) (fzero , fone) (pos 2)) ∙ pres1 (snd e)
        adjust : fst G
        adjust = pos t ℤ[ G ]· s
        invisible : isInKer p adjust
        invisible = homPresℤ· p s (pos t) ∙ cong (pos t ℤ[ C₂ ]·_) zero ∙ rUnitℤ· C₂ (pos t)
        corrected : fst col adjust ≡ w
        corrected = sym (multiply G s 2 t) ∙ cong (λ k → pos k ℤ[ G ]· s) even ∙ top
        ww : w A.· w ≡ A.1g
        ww = cong (w A.·_) (sym (A.·IdR w)) ∙ period

      classified : isSurjective E → T.∥ Marked ∥₁
      classified onto = T.map (λ { (a , z) → with-lift a z }) (onto u)

private
  abstract
    four : Test.Covers 3 (2 , tt) (2 , tt)
    four = tt

    eight : Test.Covers 7 (4 , tt) (4 , tt)
    eight = tt

    sixteen : Test.Covers 15 (8 , tt) (8 , tt)
    sixteen = tt

module Four = At 0 2 1 refl refl (2 , tt) refl four
module Eight = At 2 6 2 refl refl (4 , tt) refl eight
module Sixteen = At 6 14 4 refl refl (8 , tt) refl sixteen
