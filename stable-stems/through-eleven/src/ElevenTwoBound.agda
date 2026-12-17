{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenTwoBound where

-- Transfer the size test to a low sphere. In particular S⁷ needs
-- only a bound on the subgroup killed by 16, irrespective of odd torsion.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _^_; _·_; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import CyclicTests using (module Test)
open import ThreeByThree using (Period; send)
import SuspensionComposition
import StemThree.BoundTransfers
open import CyclicKernel using (halve)
open import EleventhDescent using (B; C; E₆; onto-six)
open import ElevenHighKernel using (A₉)
open import ElevenStability using (Stable; section; lifts)
open import NineNu using (wν; to-stable; nonzero; order; killed)
open import SixthCriterion using (wν²)
open import ZetaImage using (seven-nine)
import EleventhSixthKernel as Sixth
import SixthCriterion
import EleventhStemCandidate as E
import ElevenReversal as R
import MuProduct as M
open IsGroupHom

module Six = Torsion B (π'-comm 15 {A = S₊∙ 6}) 32
module Seven = Torsion C (π'-comm 16 {A = S₊∙ 7}) 16
module Nine = Torsion A₉ (π'-comm 18 {A = S₊∙ 9}) 16
module Large = Torsion Stable (π'-comm 22 {A = S₊∙ 13}) 16
module Small = Torsion Stable (π'-comm 22 {A = S₊∙ 13}) 8

private
  module Restrict {X Y : Group₀} (f : GroupHom X Y) (cx : Comm X) (cy : Comm Y) where
    module A = Torsion X cx 16
    module D = Torsion Y cy 16
    up : GroupHom A.group D.group
    fst up (x , p) = fst f x , send {n = 16} f x p
    snd up = makeIsGroupHom λ x y → kerGroup≡ D.scale (pres· (snd f) (fst x) (fst y))
    abstract
      onto : (s : GroupHom Y X) → ((y : fst Y) → fst f (fst s y) ≡ y) → isSurjective up
      onto s r (y , p) = T.∣ (fst s y , send {n = 16} s y p) , kerGroup≡ D.scale (r y) ∣₁

  module U = Restrict (GroupEquiv→GroupHom seven-nine)
    (π'-comm 16 {A = S₊∙ 7}) (π'-comm 18 {A = S₊∙ 9})
  module V = Restrict to-stable (π'-comm 18 {A = S₊∙ 9}) (π'-comm 22 {A = S₊∙ 13})
  f = compGroupHom E₆ Seven.scale
  X = kerGroup f
  to-seven : GroupHom X Seven.group
  fst to-seven (x , p) = fst E₆ x , p
  snd to-seven = makeIsGroupHom λ x y → kerGroup≡ Seven.scale (pres· (snd E₆) (fst x) (fst y))

  abstract
    onto-seven : isSurjective to-seven
    onto-seven (y , p) = T.map (λ { (v , t) → (v , cong (fst Seven.scale) t ∙ p) ,
      kerGroup≡ Seven.scale t }) (onto-six y)

    exponent : (x : fst X) → Period 32 B (fst x)
    exponent (x , p) = multiply B x 2 16 ∙ Sixth.sharp _
      (homPresℤ· E₆ x (pos 16) ∙ p)

    dies : isInKer f wν²
    dies = cong (fst Seven.scale) SixthCriterion.killed ∙ pres1 (snd Seven.scale)

    high : isInKer to-stable wν
    high = cong (fst (SuspensionComposition.iterate 20 9 3)) killed
      ∙ pres1 (snd (SuspensionComposition.iterate 20 9 3))

    enlarge : {G : Group₀} (a b : ℕ) (x : fst G) → Period b G x → Period (a · b) G x
    enlarge {G} a b x p = multiply G x a b ∙ cong (pos a ℤ[ G ]·_) p ∙ rUnitℤ· G (pos a)

OnSeven = Bound 16 (fst Seven.group)
Upper = Bound 8 (fst Large.group)

abstract
  from-six : Bound 32 (fst Six.group) → ¬ (wν² ≡ 1π' 17) → OnSeven
  from-six bound nz = halve to-seven onto-seven (wν² , dies) (kerGroup≡ Seven.scale SixthCriterion.killed)
    (λ p → nz (cong fst p)) 16 (λ l u → T.map
      (λ { (a , p) → a , λ i j r → kerGroup≡ f (cong fst (p i j r)) })
      (bound l (λ i → fst (u i) , exponent (u i))))

  from-seven : OnSeven → Upper
  from-seven bound = halve V.up (V.onto section lifts)
    (wν , enlarge {G = A₉} 8 2 wν order) (kerGroup≡ Large.scale high) (λ p → nonzero (cong fst p)) 8
    (StemThree.BoundTransfers.group-surjection-bound U.up
      (U.onto (GroupEquiv→GroupHom (invGroupEquiv seven-nine)) (secEq (fst seven-nine))) bound)

module Detected (nz : ¬ (M.μη² ≡ 1π' 24)) (d : E.Candidate) where
  private
    module Power = Test 7 (4 , tt) (4 , tt)
    module At (k : ℕ) where
      module G = Torsion Stable (π'-comm 22 {A = S₊∙ 13}) (k · 8)
      y : fst G.group
      y = fst d , enlarge {G = Stable} k 8 _ (E.eight d)
      module F = Generated G.group y 7 (kerGroup≡ G.scale (E.eight d))
      not-four : ¬ (fst F.hom (4 , tt) ≡ GroupStr.1g (snd G.group))
      not-four p = nz (sym (R.identity d) ∙ cong fst p)
      module Check = Power.For tt F.hom not-four not-four

  abstract
    lower : isMono (At.F.hom 1)
    lower = At.Check.mono 1

  module Complete (bound : Upper) where
    large : GroupEquiv (ℤGroup/ 8) Large.group
    large = At.Check.chart 2 bound

    abstract
      reduce : (k : ℕ) (x : fst Stable) → Period (2 ^ k) Stable x → Period 8 Stable x
      reduce zero x p = cong (pos 8 ℤ[ Stable ]·_) (sym (GroupStr.·IdR (snd Stable) x) ∙ p)
        ∙ rUnitℤ· Stable (pos 8)
      reduce (suc k) x p = cong fst (Chart.period 7 Large.group large (x ,
        multiply Stable x 8 2 ∙ reduce k (pos 2 ℤ[ Stable ]· x)
          (sym (multiply Stable x (2 ^ k) 2) ∙ cong (λ n → pos n ℤ[ Stable ]· x) (·-comm (2 ^ k) 2) ∙ p)))

      small : Bound 8 (fst Small.group)
      small l u = T.map (λ { (a , p) → a , λ i j r → kerGroup≡ Small.scale (cong fst (p i j r)) })
        (bound l (λ i → fst (u i) , enlarge {G = Stable} 2 8 _ (snd (u i))))

    chart : GroupEquiv (ℤGroup/ 8) Small.group
    chart = At.Check.chart 1 small

    mark : fst (fst (fst chart) (1 , tt)) ≡ fst d
    mark = GroupStr.·IdR (snd Stable) (fst d)
