{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThreeOnThree where

private
  module ElevenThreeUpper where
    -- At most three classes in π₁₄(S³) are killed by 27. The suspended
    -- circle filtration bounds their images in π₁₇(S⁶). The three
    -- suspensions reflect zero and each power used is invertible here.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Data.Nat using (ℕ; suc; _·_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
    open import Cubical.Algebra.Group.MorphismProperties using
      (compGroupHom; GroupEquiv→GroupHom; isInjective→isMono)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.TorsionTransfer using (module Torsion; module At; Inverse; inverse; two; compose)
    open import StemSeven.CircleExponents using (Exponent)
    open import StemThree.FiniteFamilyBound
    open import SuspensionComposition using (iterate)
    open import MarkedSeventh using (seventh-stem)
    open import ThreeByThree using (send; Reflects; Period)
    open import LongMooreReadout using (G; H; E; read)
    import SevenAlgebra
    import StemEightBound
    import EleventhFifthKernel as Fifth
    import ElevenBottom
    open IsGroupHom using (pres1)

    cg = π'-comm 12 {A = S₊∙ 3}
    ch = π'-comm 15 {A = S₊∙ 6}
    Low = Torsion.group G cg

    private
      module Upper (n : ℕ) (small : ImageBound 3 (read n)) (r : ℕ) where
        p = suc (2 · r)
        a = Torsion.scale G cg 4
        b = Torsion.scale H ch n
        h = compGroupHom a (compGroupHom E b)
        module M = At cg ch h p

        abstract
          cancel : (A : Group₀) (m : ℕ) → Inverse p m → (x : fst A) →
            Period p A x → Period m A x → x ≡ GroupStr.1g (snd A)
          cancel A m (i , v) x d z = sym (v A x d)
            ∙ cong (pos i ℤ[ A ]·_) z ∙ rUnitℤ· A (pos i)

          triple : Reflects p E
          triple x t z = ElevenBottom.double-reflect r x t
            (cancel Fifth.A 2 (two r) (fst (iterate 13 2 2) x)
              (send (iterate 13 2 2) x t) (Fifth.killed (fst (iterate 13 2 2) x) z))

          detect : Inverse p n → isInjective M.restriction
          detect v (x , t) z = kerGroup≡ M.X.scale
            (cancel G 4 (compose {m = 2} {n = 2} (two r) (two r)) x t
              (triple (fst a x) (send a x t)
                (cancel H n v (fst E (fst a x)) (send (compGroupHom a E) x t) (cong fst z))))

          estimate : Inverse p n → Bound 3 (fst (Low p))
          estimate v l f = T.map (λ { (c , e) → c , λ i j z →
            isInjective→isMono M.restriction (detect v) {x = f i} {y = f j}
              (kerGroup≡ M.Y.scale (e i j z)) }) (small l (λ i → fst (f i)))

      B = π'Gr 16 (S₊∙ 9)
      e = StemEightBound.seven-nine
      i = GroupEquiv→GroupHom e
      abstract
        base : Exponent 2 B
        base x = let y = invEq (fst e) x in
          cong (pos 2 ℤ[ B ]·_) (sym (secEq (fst e) x))
          ∙ sym (homPresℤ· i y (pos 2)) ∙ cong (fst i) (SevenAlgebra.source y)
          ∙ pres1 (snd i)

        image : ImageBound 3 (read 8960)
        image = LongMooreReadout.bound (seventh-stem 0) base

    abstract
      bound : (r : ℕ) → Inverse (suc (2 · r)) 8960 → Bound 3 (fst (Low (suc (2 · r))))
      bound = Upper.estimate 8960 image

      three : Bound 3 (fst (Low 3))
      three = bound 1 (inverse 3 8960 2 5973 refl)

      nine : Bound 3 (fst (Low 9))
      nine = bound 4 (inverse 9 8960 2 1991 refl)

      twenty-seven : Bound 3 (fst (Low 27))
      twenty-seven = bound 13 (inverse 27 8960 20 6637 refl)

-- A bound of three on the 27-torsion, together with the Moore
-- coextension, determines all 3-power torsion in π₁₄(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _^_; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import CyclicTests using (module Test)
open import PrimeTransfer using (Reduced; module Powers)
open import RimThree using (D)
open import ElevenThreeLow using (order-three)
open import ThreeByThree using (Period)

module At (n : ℕ) = Torsion D (π'-comm 12 {A = S₊∙ 3}) n
module Small = At 3
module Large = At 27
module Triple = Test 2 (1 , tt) (1 , tt)

private
  abstract
    enlarge : (k : ℕ) (x : fst D) → Period 3 D x → Period (k · 3) D x
    enlarge k x p = multiply D x k 3 ∙ cong (pos k ℤ[ D ]·_) p ∙ rUnitℤ· D (pos k)

  module Mark (k : ℕ) (x : fst D) (p : Period 3 D x) (h : ¬ (x ≡ 1π' 14)) where
    module K = At (k · 3)
    y : fst K.group
    y = x , enlarge k x p
    module F = Generated K.group y 2 (kerGroup≡ K.scale p)
    nz : ¬ (fst F.hom (1 , tt) ≡ GroupStr.1g (snd K.group))
    nz e = h (sym (GroupStr.·IdR (snd D) x) ∙ cong fst e)

    chart : Bound 3 (fst K.group) → GroupEquiv (ℤGroup/ 3) K.group
    chart = Triple.For.chart tt F.hom nz nz

module From (bound : Bound 3 (fst Large.group)) where
  abstract
    large : T.∥ GroupEquiv (ℤGroup/ 3) Large.group ∥₁
    large = T.map (λ { (x , p , h) → Mark.chart 9 x p h bound }) order-three

    period : (x : fst D) → Period 27 D x → Period 3 D x
    period x q = T.rec (ST.squash₂ _ _) (λ e → cong fst (Chart.period 2 Large.group e (x , q))) large

    reduced : Reduced 3 D
    reduced x e = period x (multiply D x 3 9 ∙ cong (pos 3 ℤ[ D ]·_)
      (multiply D x 3 3 ∙ e) ∙ rUnitℤ· D (pos 3))

    reduce : (k : ℕ) (x : fst D) → Period (3 ^ k) D x → Period 3 D x
    reduce = Powers.reduce 3 D reduced

    small : Bound 3 (fst Small.group)
    small l f = T.map (λ { (label , u) → label ,
      λ i j p → kerGroup≡ Small.scale (cong fst (u i j p)) })
      (bound l (λ i → fst (f i) , enlarge 9 _ (snd (f i))))

    chart : T.∥ GroupEquiv (ℤGroup/ 3) Small.group ∥₁
    chart = T.map (λ { (x , p , h) → Mark.chart 1 x p h small }) order-three

open ElevenThreeUpper using (twenty-seven)
open From twenty-seven public
