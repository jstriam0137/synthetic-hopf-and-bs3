{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenBinaryMarked where

-- Both enumerations use finite suspension images and an independent
-- second coset. The same selection of involutions supplies each chart.

private module BinaryTwoCosets where
  -- For a restricted image of index two, choose an extra coset
  -- representative from a prescribed finite list. Existence may use
  -- a merely given Hopf detector. Neither the detector nor the proof
  -- of existence is needed to compare the resulting labels.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; secEq)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat using (ℕ; zero; suc; _·_; _^_)
  open import Cubical.Data.Fin.Base using (Fin; any?)
  open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
  open import Cubical.Data.Sigma using (_×_; ≡-×)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_; Discrete; mapDec)
  open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import StemThree.FiniteFamilyBound using (Bound)
  open import ThreeByThree using (send)
  open import BinaryInvolutions using (module Along)
  open import BinarySaturation using (Size)
  open import FiniteKernelLift using (Family)
  open import KernelLabels using (restricted)
  open import OrderedInvolutions using (choose)
  import FibreSelection
  open IsGroupHom

  module At {G H : Group₀} (c : Comm G) (d : Comm H) (f : GroupHom G H)
    (r n m : ℕ) (s : Size (m · 2) H) (b : Bound n (Ker (restricted c f r)))
    (e : Fin (n · m) ≃ fst (Torsion.group G c (2 ^ r))) where
    module A = Torsion G c (2 ^ r)
    module B = Torsion H d (2 ^ r)
    private
      module V = GroupStr (snd A.group)
      module U = GroupStr (snd B.group)
      module W = GroupStr (snd H)
      module I = Iso (Iso-Fin×Fin-Fin· {m} {2})
      E : fst A.group → fst B.group
      E x = fst f (fst x) , send {n = 2 ^ r} f _ (snd x)

      abstract
        dec : Discrete (fst B.group)
        dec = T.rec isPropDiscrete (λ t → Along.AtSize.dec {H} d (m · 2) t r) s

      all : Family (n · m) (fst A.group)
      all = fst e , λ {i} {j} p → sym (retEq e i) ∙ cong (invEq e) p ∙ retEq e j

      image = FibreSelection.At.choose (restricted c f r) n m b all
        (λ i j → mapDec (cong fst) (λ t q → t (kerGroup≡ B.scale q))
          (dec (E (fst e i)) (E (fst e j))))
      pre : Fin m → fst A.group
      pre i = fst e (fst image i)

    Outside : fst B.group → Type₀
    Outside x = (z : fst A.group) → ¬ (fst f (fst z) ≡ fst x)

    private
      outside? : (x : fst B.group) → Dec (Outside x)
      outside? x with any? {n = n · m} {P = λ i → E (fst e i) ≡ x}
        (λ i → dec (E (fst e i)) x)
      ... | yes (i , t) = no (λ p → p (fst e i) (cong fst t))
      ... | no a = yes (λ z t → a (invEq e z ,
        cong E (secEq e z) ∙ kerGroup≡ B.scale t))

      module Extra (x : fst B.group) (new : Outside x) where
        row : Fin m → Fin 2 → fst B.group
        row i (zero , tt) = E (pre i)
        row i (suc zero , tt) = E (pre i) U.· x

        mixed : (i j : Fin m) → E (pre i) ≡ E (pre j) U.· x → Empty.⊥
        mixed i j p = new (V.inv (pre j) V.· pre i)
          (pres· (snd f) _ _ ∙ cong₂ W._·_ (presinv (snd f) _) (cong fst p)
            ∙ W.·Assoc _ _ _ ∙ cong (W._· fst x) (W.·InvL _) ∙ W.·IdL _)

        sep : (i j : Fin m) (k l : Fin 2) → row i k ≡ row j l →
          Path (Fin m × Fin 2) (i , k) (j , l)
        sep i j (zero , tt) (zero , tt) p = ≡-× (snd image i j (cong fst p)) refl
        sep i j (zero , tt) (suc zero , tt) p = Empty.rec (mixed i j p)
        sep i j (suc zero , tt) (zero , tt) p = Empty.rec (mixed j i (sym p))
        sep i j (suc zero , tt) (suc zero , tt) p =
          ≡-× (snd image i j (GroupTheory.·CancelR H (fst x) (cong fst p))) refl

        rows : Family (m · 2) (fst B.group)
        rows = (λ i → row (fst (I.inv i)) (snd (I.inv i))) ,
          λ {i} {j} p → sym (I.sec i) ∙ cong I.fun (sep _ _ _ _ p) ∙ I.sec j

    abstract
      family : (l : ℕ) (v : Fin l → fst B.group) →
        T.∥ Σ[ i ∈ Fin l ] Outside (v i) ∥₁ → Family (m · 2) (fst B.group)
      family l v t = let i , q = choose (λ j → Outside (v j)) (λ j → outside? (v j)) t
                     in Extra.rows (v i) q

private module EighteenFifthLabels where
  -- Test the finite list of composites (63 x) σ₁₆. For the lift
  -- detected by the seventh stem, its Hopf value is 120 σ₉²,
  -- the nonzero midpoint of the order-sixteen axis.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv; invEq; secEq)
  open import Cubical.Data.Nat using (snotz)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
  open import Cubical.Data.Sigma using (≃-×)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion; inverse)
  open import StemSeven.Projection using (G)
  open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import ChosenCharts using (module All)
  open import RimProjection using (complete)
  open import StablePrecomposition using (module StableRight)
  open import ThreeByThree using (send)
  open import FiveFibre using (James; Agreement)
  open import EleventhDescent using (A)
  open import FourteenthDescent using (A₉)
  open import FifteenMiddle using (twenty-four-nine)
  open import KernelLabels using (restricted)
  open import EighteenFourthLine using (four-keys; Whole; module Four)
  open import EighteenFourthBinaryImage using (A₄; E₄; c₄; H; module L; family; module On)
  open import EighteenSixExact using (A₅; c₅)
  open import FiniteKernelLift using (Family)
  open import BinarySaturation using (Size)
  import BinaryJamesFour as J₂
  import ElevenJamesImage as J
  import ElevenLowExponent
  import FiveJames
  import EighteenFourthKernel as K

  open IsGroupHom

  module Five = Torsion A₅ c₅ 8
  private
    module D = GroupStr (snd G)
    module B = GroupStr (snd A₉)
    right = StableRight.precompose 7 7 (σ 7) (S₊∙ 9)
    product = StableRight.precompose 7 7 (σ 7) (S₊∙ 5)

    abstract
      table : Fin 2016 ≃ fst A
      table = compEquiv (invEquiv (factorEquiv {4} {504}))
        (compEquiv (≃-× (invEquiv (factorEquiv {2} {2})) (idEquiv _))
          (fst (All.sixteen-five complete)))

      bound : Bound 64 (Ker (restricted c₄ E₄ 3))
      bound = T.rec2 (isPropBound _ _) (λ { (h , p) e → K.On.bound h p e 3 })
        FiveJames.extension twenty-four-nine

    value : fst A → fst Five.group
    value x = fst product (pos 63 ℤ[ A ]· x) ,
      send {n = 8} product _ (sym (multiply A x 8 63) ∙ ElevenLowExponent.five x)

    abstract
      read : (h : James) (x : fst A) → fst (J₂.H h) x ≡ J.b →
        fst (H h) (fst (value x)) ≡ fst family fone
      read h x p = L.Right.natural 21 14 (σ 6) h (pos 63 ℤ[ A ]· x)
        ∙ cong (fst right) (homPresℤ· (J₂.H h) x (pos 63)
          ∙ cong (pos 63 ℤ[ G ]·_) p
          ∙ sym (D.·IdR _) ∙ snd (inverse 2 63 1 31 refl) G J.b J.b-two)
        ∙ sym (B.·IdR (fst right J.b))

  module Given (e : GroupEquiv Whole Four.group) (s : Size 32 A₅) where
    private
      module V = BinaryTwoCosets.At c₄ c₅ E₄ 3 64 16 s bound (compEquiv four-keys (fst e))
      abstract
        hit : T.∥ Σ[ i ∈ Fin 2016 ] V.Outside (value (fst table i)) ∥₁
        hit = T.rec T.squash₁ (λ { (h , p) → T.map
          (λ { (x , _ , t) → invEq table x , λ z q →
            snotz (cong fst (snd family {fone} {fzero}
              (sym (read h x t)
                ∙ cong (fst (H h)) (sym (cong (λ y → fst (value y)) (secEq table x)) ∙ sym q)
                ∙ On.X.annihilate h p (fst z)))) }) (J.sample h p) }) FiveJames.extension

    labels : Family 32 (fst Five.group)
    labels = V.family 2016 (λ i → value (fst table i)) hit

private module EighteenSixthLabels where
  -- The extra coset comes from precomposing one of the sixteen
  -- classes in the previous diagonal with the suspended Hopf map.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv; invEq; secEq)
  open import Cubical.Data.Nat using (snotz)
  open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
  open import Cubical.Data.Sigma using (≃-×)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Morphisms
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
  open import LowProducts using (η)
  open import MuProduct using (module Right)
  open import SixHopfParity using (module L)
  open import ThirteenUpperCharts using (twenty-four-eleven; module OnEleven)
  open import FourteenSevenEleven using (marked-eleven)
  open import SeventeenSixExponent using (module Twelve)
  open import SeventeenSix using (twenty-three-six)
  open import KernelLabels using (restricted; widen)
  open import EighteenFifthImage using (family)
  open import EighteenSixExact using (A₅; A₆; c₅; c₆; E₅; H; module On)
  open import FiniteKernelLift using (Family)
  open import BinarySaturation using (Size)
  open import InvolutiveBasis using (Model; indices)
  import SixJames
  import SixteenFifthMono as Prev
  import SeventeenSixExact as S
  import EighteenSixLower as K

  open IsGroupHom

  module Five = Torsion A₅ c₅ 8
  module Six = Torsion A₆ c₆ 8
  private
    abstract
      table : Fin 16 ≃ fst S.A₆
      table = compEquiv (invEquiv (factorEquiv {2} {8}))
        (compEquiv (≃-× (idEquiv _) (compEquiv (invEquiv (factorEquiv {2} {4}))
          (≃-× (idEquiv _) (invEquiv (factorEquiv {2} {2}))))) (fst twenty-three-six))

      bound : Bound 2 (Ker (restricted c₅ E₅ 3))
      bound = T.rec2 (isPropBound _ _) (λ { (h , p) e → K.At.small h p e 3 })
        SixJames.extension marked-eleven

    value : fst S.A₆ → fst Six.group
    value x = fst (Right.by-η (S₊∙ 6) 20) x ,
      widen A₆ 1 3 (2 , refl) _ (Right.twice (S₊∙ 6) 20 x)

  module Given (e : GroupEquiv Model Five.group) (s : Size 32 A₆) where
    private
      module V = BinaryTwoCosets.At c₅ c₆ E₅ 3 2 16 s bound (compEquiv indices (fst e))
      abstract
        hit : T.∥ Σ[ i ∈ Fin 16 ] V.Outside (value (fst table i)) ∥₁
        hit = T.rec T.squash₁ (λ { (h , p) → T.map
          (λ { (x , t) → invEq table x , λ z q →
            snotz (cong fst (snd family {fone} {fzero}
              (sym (L.Right.natural 22 21 (η 19) h x
                ∙ cong (fst (Right.by-η (S₊∙ 11) 20)) t ∙ sym OnEleven.correction)
                ∙ cong (fst (H h)) (sym (cong (λ y → fst (value y)) (secEq table x)) ∙ sym q)
                ∙ On.annihilate h p (fst z) ∙ sym (pres1 (snd twenty-four-eleven))))) })
            (Prev.At.surjective h p Twelve.generator) }) SixJames.extension

    labels : Family 32 (fst Six.group)
    labels = V.family 16 (λ i → value (fst table i)) hit

open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import EighteenSixExact using (A₅; A₆; c₅; c₆)
open import EighteenOctonion using (large-seven)
open import EighteenLowMarked public using (third; fourth)
open EighteenFifthLabels using (module Five)
open EighteenSixthLabels using (module Six)
open import OrderedInvolutions using (module Enumerate; module With)
open import InvolutiveBasis using (Model)
module F = EighteenFifthLabels
module S = EighteenSixthLabels
import EighteenSevenExponent as H
import EighteenOrders as Count

abstract
  fifth : GroupEquiv Model Five.group
  fifth = With.chart {A₅} c₅
    (Enumerate.table {A₅} c₅ Count.five (F.Given.labels fourth Count.five))
    H.five H.five-bits (H.to-five large-seven)

  sixth : GroupEquiv Model Six.group
  sixth = With.chart {A₆} c₆
    (Enumerate.table {A₆} c₆ Count.six (S.Given.labels fifth Count.six))
    H.six H.six-bits (H.to-six large-seven)
