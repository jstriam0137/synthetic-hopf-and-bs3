{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenChart where

-- An exact order-nine class and a size bound on the 27-torsion
-- determine the entire 3-primary subgroup. The input class can be
-- supplied in a second group with equivalent 27-torsion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _^_; _·_; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import CyclicTests using (module Test)
open import ThreeByThree using (Period; send)

Order : Group₀ → Type₀
Order G = Σ[ x ∈ fst G ] Period 9 G x × (¬ (Period 3 G x))

private
  module Nine = Test 8 (3 , tt) (3 , tt)

  abstract
    enlarge : (G : Group₀) (k : ℕ) (x : fst G) → Period 9 G x → Period (k · 9) G x
    enlarge G k x p = multiply G x k 9 ∙ cong (pos k ℤ[ G ]·_) p ∙ rUnitℤ· G (pos k)

module On (A : Group₀) (c : Comm A) where
  module At (n : ℕ) = Torsion A c n
  module Small = At 9
  module Large = At 27
  private module M = GroupStr (snd A)

  module Along (B : Group₀) (d : Comm B)
    (e : GroupEquiv Large.group (Torsion.group B d 27)) where
    private
      module N = Torsion B d 27
      up = GroupEquiv→GroupHom e
      down = GroupEquiv→GroupHom (invGroupEquiv e)

    abstract
      pull : Order B → Order A
      pull (x , p , h) = fst a , cong fst nine , λ q → h (cong fst
        (subst (Period 3 N.group) (secEq (fst e) b)
          (send up a (kerGroup≡ Large.scale q))))
        where
        b : fst N.group
        b = x , enlarge B 3 x p
        a : fst Large.group
        a = fst down b
        nine : Period 9 Large.group a
        nine = send down b (kerGroup≡ N.scale p)

  module Mark (k : ℕ) (o : Order A) where
    module K = At (k · 9)
    y : fst K.group
    y = fst o , enlarge A k _ (fst (snd o))
    module F = Generated K.group y 8 (kerGroup≡ K.scale (fst (snd o)))
    nz : ¬ (fst F.hom (3 , tt) ≡ GroupStr.1g (snd K.group))
    nz e = snd (snd o) (cong fst e)

    chart : Bound 9 (fst K.group) → GroupEquiv (ℤGroup/ 9) K.group
    chart = Nine.For.chart tt F.hom nz nz

  module From (bound : Bound 9 (fst Large.group)) (order : T.∥ Order A ∥₁) where
    abstract
      large : T.∥ GroupEquiv (ℤGroup/ 9) Large.group ∥₁
      large = T.map (λ o → Mark.chart 3 o bound) order

      period : (x : fst A) → Period 27 A x → Period 9 A x
      period x p = T.rec (M.is-set _ _) (λ e → cong fst (Chart.period 8 Large.group e (x , p))) large

      reduce : (k : ℕ) (x : fst A) → Period (3 ^ k) A x → Period 9 A x
      reduce zero x p = cong (pos 9 ℤ[ A ]·_) (sym (M.·IdR x) ∙ p) ∙ rUnitℤ· A (pos 9)
      reduce (suc k) x p = period x (multiply A x 9 3 ∙ reduce k (pos 3 ℤ[ A ]· x)
        (sym (multiply A x (3 ^ k) 3) ∙ cong (λ n → pos n ℤ[ A ]· x) (·-comm (3 ^ k) 3) ∙ p))

      small : Bound 9 (fst Small.group)
      small l f = T.map (λ { (label , u) → label ,
        λ i j p → kerGroup≡ Small.scale (cong fst (u i j p)) })
        (bound l (λ i → fst (f i) , enlarge A 3 _ (snd (f i))))

      chart : T.∥ GroupEquiv (ℤGroup/ 9) Small.group ∥₁
      chart = T.map (λ o → Mark.chart 1 o small) order

open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import StableStems.Range using (module Stem)
open import ElevenCubic using (A)
import ElevenAtThree

module Five = On A (π'-comm 14 {A = S₊∙ 5})
module Small = Five.Small
module Large = Five.Large
module Mark = Five.Mark

abstract
  pull : Order (Stem.G 11 0) → Order A
  pull = Five.Along.pull (Stem.G 11 0) (π'-comm 22 {A = S₊∙ (Stem.dimension 11 0)})
    (ElevenAtThree.Stable.Power.equivalence 0 3)

module From (bound : Bound 9 (fst Large.group)) (order : T.∥ Order (Stem.G 11 0) ∥₁) where
  at-five : T.∥ Order A ∥₁
  at-five = T.map pull order

  open Five.From bound at-five public
