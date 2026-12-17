{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenLower where

private
  module PowerComparison where
    -- Unique lifting for a single multiplication square implies unique
    -- lifting for all its iterates, without an ambient exponent bound.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat using (ℕ; suc; zero; _^_)
    open import Cubical.Data.Int.Base using (pos)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.TorsionTransfer using (Comm; module Torsion; module At)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import MultipleLift using (Divides)
    open import ThreeByThree using (Reflects)
    open IsGroupHom

    module Along {A B : Group₀} (p : ℕ) (f : GroupHom A B) (d : Divides p f) (r : Reflects p f) where
      private
        module X = GroupStr (snd A)
        module Y = GroupStr (snd B)

      abstract
        lift-power : (k : ℕ) → Divides (p ^ k) f
        lift-power zero x y e = T.∣ x , X.·IdR x , sym e ∙ Y.·IdR y ∣₁
        lift-power (suc k) x y e = T.rec T.squash₁ (λ { (v , q , h) →
          T.map (λ { (u , l , t) → u ,
            multiply A u p (p ^ k) ∙ cong (pos p ℤ[ A ]·_) l ∙ q , t })
            (lift-power k v y (sym h)) }) (d x _ (sym (multiply B y p (p ^ k)) ∙ e))

        reflect : (k : ℕ) → Reflects (p ^ k) f
        reflect zero x e _ = sym (X.·IdR x) ∙ e
        reflect (suc k) x e h = reflect k x
          (r _ (sym (multiply A x p (p ^ k)) ∙ e)
            (homPresℤ· f x (pos (p ^ k)) ∙ cong (pos (p ^ k) ℤ[ B ]·_) h ∙ rUnitℤ· B _)) h

      module AtPower (ca : Comm A) (cb : Comm B) (k : ℕ) where
        module L = Torsion A ca (p ^ k)
        module M = Torsion B cb (p ^ k)

        private
          bij : BijectionIso L.group M.group
          BijectionIso.fun bij = At.restriction ca cb f (p ^ k)
          BijectionIso.inj bij x e = kerGroup≡ L.scale (reflect k (fst x) (snd x) (cong fst e))
          BijectionIso.surj bij y = T.map (λ { (v , q , h) → (v , q) , kerGroup≡ M.scale h })
            (lift-power k X.1g (fst y) (snd y ∙ sym (pres1 (snd f))))

        equivalence : GroupEquiv L.group M.group
        equivalence = BijectionIsoToGroupEquiv bij

        computes : (x : fst L.group) → fst (fst (fst equivalence) x) ≡ fst f (fst x)
        computes x = refl

private
  module EleventhDivision where
    -- A division by three after suspension from S⁵ to S¹³ can be
    -- lifted through all eight suspensions, with the quotient prescribed.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.Homotopy.Group.Base using (π'-comm)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import StemSeven.TorsionTransfer using (inverse)
    open import MultipleLift using (Divides; module By)
    open import SuspensionComposition using (iterate)
    open import EleventhDescent using (E₅; E₆; C; twice-five; onto-six)
    import OddDivision as O
    import EleventhFifthKernel as Fifth
    import EleventhSixthKernel as Sixth
    import EleventhTransfer

    private
      module AtFive = O.At (π'-comm 14 {A = S₊∙ 5}) E₅
      module AtSix = O.At (π'-comm 15 {A = S₊∙ 6}) E₆
      inv = inverse 2 3 1 1 refl

    abstract
      five : Divides 3 E₅
      five = AtFive.square (AtFive.from-period 2 inv Fifth.killed) twice-five

      six : Divides 3 E₆
      six = AtSix.square (AtSix.from-period 2 inv Sixth.sharp)
        (λ x → onto-six (pos 2 ℤ[ C ]· x))

      double : Divides 3 (iterate 15 4 2)
      double = By.compose 3 E₅ E₆ five six

      division : Divides 3 (iterate 15 4 8)
      division = By.compose 3 (iterate 15 4 2) (iterate 17 6 6) double EleventhTransfer.at-three

-- The two marked pieces are independent as coset coordinates.
-- This does not decide the additive extension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import MultipleLift using (Divides; module By)
import ElevenHighKernel as High
import WordTransfer
import WordTestEight
import WordTestTen
open import StemThree.CyclicPower using (module Generated)
open import CyclicTests using (module Test)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; inverse)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate)
open import ThreeByThree using (Nine; Period; Reflects; send; module Transfer; module Detect)
open import ElevenCubic using (A; D; H; Candidate; indivisible)
open import OddDivision using (Indivisible; preserve)
import EleventhSixthKernel as Six
import ElevenSevenKernel as Seven
import ElevenPrimary as P
import ElevenBottom as K
import BetaOne as B

module Stable = Stem 11

E : GroupHom A (Stable.G 0)
E = iterate 15 4 8

comm : Comm A
comm = π'-comm 14 {A = S₊∙ 5}

abstract
  reflect : Reflects 3 E
  reflect x p e = sym (snd (inverse 3 4 1 1 refl) A x p)
    ∙ cong (pos 1 ℤ[ A ]·_) (Six.sharp-twice x (Seven.injective _
      (High.Odd.stable 1 _ (send (iterate 15 4 4) x p) e))) ∙ rUnitℤ· A (pos 1)

  at-five : T.∥ Nine 9 A ∥₁
  at-five = T.rec T.squash₁ (λ { ((x , e) , p) → T.map
    (λ { (y , q , nz , k) → Detect.nine comm H x y 3 p
      (cong (pos 3 ℤ[ D ]·_) e ∙ B.three 8) (λ z → B.nonzero 8 (sym e ∙ z))
      q nz k }) K.kernel-three }) P.exists

private
  module OrderNine = Test 8 (3 , tt) (3 , tt)

module Across {G : Group₀} (c : Comm G) (f : GroupHom A G)
  (division : Divides 3 f) (detects : Reflects 3 f) where
  open IsGroupHom
  module All = PowerComparison.Along 3 f division detects
  module Power = All.AtPower comm c

  -- This holds even for a lift whose order is not known.
  abstract
    indivisible-image : (x : Candidate) → Indivisible 3 G (fst f (fst x))
    indivisible-image x = preserve f 3 division (fst x) (indivisible x)

    nine : T.∥ Nine 9 G ∥₁
    nine = T.map (Transfer.along f comm (All.reflect 2)) at-five

    marked : T.∥ Σ[ x ∈ fst G ] Period 9 G x × Indivisible 3 G x ∥₁
    marked = T.map (λ { (x , p) → fst f (fst x) , send f _ p , indivisible-image x }) P.exists

  module AtRoot (w : P.Root) where
    x = fst f (fst (fst w))
    u = fst (fst (snd w))

    abstract
      period : Period 9 G x
      period = send f _ (P.nine w)

      equation : pos 3 ℤ[ G ]· x ≡ fst f (fst P.through u)
      equation = sym (homPresℤ· f _ (pos 3)) ∙ cong (fst f) (snd (snd w))

      -- The order-nine test is now on the small group π₁₄(S³)[3].
      descend : Period 3 G x → u ≡ 1π' 14
      descend p = K.double-reflect 1 u (snd (fst (snd w))) (sym (K.double u)
        ∙ detects _ (send P.through u (snd (fst (snd w)))) (sym equation ∙ p))

      ascend : u ≡ 1π' 14 → Period 3 G x
      ascend p = equation ∙ cong (fst f) (cong (fst P.through) p ∙ pres1 (snd P.through))
        ∙ pres1 (snd f)

    module Cycle = Generated G x 8 period

    abstract
      cyclic : ¬ (u ≡ 1π' 14) → isMono Cycle.hom
      cyclic h = OrderNine.For.mono tt Cycle.hom (λ z → h (descend z)) (λ z → h (descend z))

private
  abstract
    nine-lift : Divides 3 (iterate 15 4 4)
    nine-lift = By.compose 3 (iterate 15 4 2) (iterate 17 6 2) EleventhDivision.double
      (WordTransfer.On.By.transfer 4 3 (WordTestEight.general 3 (inverse 3 2 2 1 refl)))

    eleven-lift : Divides 3 (iterate 15 4 6)
    eleven-lift = By.compose 3 (iterate 15 4 4) (iterate 19 8 2) nine-lift
      (WordTransfer.On.By.transfer 6 3 (WordTestTen.general 3 (inverse 3 2 2 1 refl)))

-- All three kernel tests follow from the final one.
module OnSeven = Across (π'-comm 16 {A = S₊∙ 7}) (iterate 15 4 2) EleventhDivision.double
  (λ x p h → reflect x p (cong (fst (iterate 17 6 6)) h ∙ IsGroupHom.pres1 (snd (iterate 17 6 6))))
module OnNine = Across (π'-comm 18 {A = S₊∙ 9}) (iterate 15 4 4) nine-lift
  (λ x p h → reflect x p (cong (fst (iterate 19 8 4)) h ∙ IsGroupHom.pres1 (snd (iterate 19 8 4))))
module OnEleven = Across (π'-comm 20 {A = S₊∙ 11}) (iterate 15 4 6) eleven-lift
  (λ x p h → reflect x p (cong (fst (iterate 21 10 2)) h ∙ IsGroupHom.pres1 (snd (iterate 21 10 2))))

module To {G : Group₀} (c : Comm G) (e : GroupEquiv (Stable.G 0) G) where
  private
    h = GroupEquiv→GroupHom e
    open IsGroupHom

  f = compGroupHom E h

  abstract
    division : Divides 3 f
    division = By.compose 3 E h EleventhDivision.division (By.equivalence 3 e)

    detects : Reflects 3 f
    detects x p t = reflect x p
      (sym (retEq (fst e) _) ∙ cong (invEq (fst e)) (t ∙ sym (pres1 (snd h))) ∙ retEq (fst e) _)

  open Across c f division detects public
