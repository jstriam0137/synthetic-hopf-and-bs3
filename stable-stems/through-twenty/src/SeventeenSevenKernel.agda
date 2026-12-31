{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenSevenKernel where

-- The only possible binary loss under E² from S⁷ is σ′μη.
-- Its chosen James coordinate is nonzero.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms

private module BinaryRetractBound where
  -- A dyadic exponent bound passes back to a finitely generated
  -- odd-torsion-free retract, even if the comparison loses a
  -- two-divisible kernel and the estimate has an odd factor.
  open import Cubical.Data.Nat using (ℕ; suc; zero; _·_; _^_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (_×_)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group; AbGroupStr)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import GeneratedFrames using (Generated)
  open import RelativeMultiple using (Killed)
  open import ThreeByThree using (Period)
  import OddScalar
  open IsGroupHom

  module At (V : AbGroup ℓ-zero) where
    G = AbGroup→Group V
    private module A = GroupStr (snd G)
    Odd = (r : ℕ) (x : fst G) → Period (suc (2 · r)) G x → x ≡ A.1g

    module Along {X Y : Group₀} (s : GroupHom G X) (r : GroupHom X G)
      (ret : (x : fst G) → fst r (fst s x) ≡ x)
      (i : GroupHom X Y)
      (halve : (x : fst X) → isInKer i x →
        T.∥ Σ[ y ∈ fst X ] isInKer i y × (pos 2 ℤ[ X ]· y ≡ x) ∥₁)
      (k b : ℕ) (top : (x : fst G) →
        isInKer i (pos (suc (2 · b)) ℤ[ X ]· (pos (2 ^ k) ℤ[ X ]· (fst s x)))) where
      private
        n = 2 ^ k
        m = suc (2 · b)
        g = Torsion.scale G (AbGroupStr.+Comm (snd V)) n
        module I = OddScalar.Image V V g using (module F; bound)
        abstract
          divide : (l : ℕ) (x : fst X) → isInKer i x →
            T.∥ Σ[ y ∈ fst X ] pos (2 ^ l) ℤ[ X ]· y ≡ x ∥₁
          divide zero x q = T.∣ x , GroupStr.·IdR (snd X) x ∣₁
          divide (suc l) x q = T.rec T.squash₁ (λ { (v , t , p) → T.map
            (λ { (z , a) → z , multiply X z 2 (2 ^ l) ∙ cong (pos 2 ℤ[ X ]·_) a ∙ p })
            (divide l v t) }) (halve x q)

          covers : I.F.Covers {W = V} g
          covers x = T.map (λ { (v , t) → (fst r v A.· A.inv (pos b ℤ[ G ]· x)) ,
            cong (pos 2 ℤ[ G ]·_) (pres· (snd g) (fst r v) _
              ∙ cong (fst g (fst r v) A.·_) (presinv (snd g) _ ∙ cong A.inv (homPresℤ· g x (pos b))))
            ∙ pres· (snd two) _ _
            ∙ cong₂ A._·_ (sym (multiply G (fst r v) 2 n)
              ∙ sym (homPresℤ· r v (pos (2 · n))) ∙ cong (fst r) t
              ∙ homPresℤ· r _ (pos m)
              ∙ cong (pos m ℤ[ G ]·_) (homPresℤ· r (fst s x) (pos n) ∙ cong (fst g) (ret x)))
              (presinv (snd two) _ ∙ cong A.inv (sym (multiply G (fst g x) 2 b)))
            ∙ sym (A.·Assoc _ _ _) ∙ cong (fst g x A.·_) (A.·InvR _) ∙ A.·IdR _ })
            (divide (suc k) _ (top x))
            where
            two : GroupHom G G
            two = Torsion.scale G (AbGroupStr.+Comm (snd V)) 2

      abstract
        bound : Generated V → Odd → Killed n G
        bound gen odd x = T.rec (A.is-set _ _) (λ { (l , t) → odd l _ (t x) }) (I.bound gen covers)

private module CyclicInvolutionReading where
  -- A homomorphism into the involutions of an even cyclic group
  -- has a canonical binary coordinate. Every nonzero mark reads 1.
  open import Cubical.Foundations.Equiv using (secEq)
  open import Cubical.Data.Nat using (ℕ; suc; _·_)
  open import Cubical.Data.Fin.Base using (fone)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import ThreeByThree using (Period)
  import CyclicSubgroupChart
  open IsGroupHom

  module At {G Y : Group₀} (c : Comm Y) (r n : ℕ) (size : 2 · suc r ≡ suc n)
    (e : GroupEquiv (ℤGroup/ suc n) Y) (f : GroupHom G Y)
    (order : (x : fst G) → Period 2 Y (fst f x)) where
    private
      module A = Torsion Y c 2
      D = CyclicSubgroupChart.At.chart c 0 r n size e
      into : GroupHom G A.group
      fst into x = fst f x , order x
      snd into = makeIsGroupHom λ x y → kerGroup≡ A.scale (pres· (snd f) x y)
      back = GroupEquiv→GroupHom (invGroupEquiv D)
    coordinate : GroupHom G (ℤGroup/ 2)
    coordinate = compGroupHom into back

    abstract
      forget : (x : fst G) → isInKer coordinate x → isInKer f x
      forget x p = cong fst (sym (secEq (fst D) (fst into x))
        ∙ cong (fst (fst D)) p ∙ pres1 (snd D))

      zero : (x : fst G) → isInKer f x → isInKer coordinate x
      zero x p = cong (fst back) (kerGroup≡ A.scale p) ∙ pres1 (snd back)

      mark : (x : fst G) → ¬ isInKer f x → fst coordinate x ≡ fone
      mark x h = ℤ/2-elim {A = λ i → fst coordinate x ≡ i → fst coordinate x ≡ fone}
        (λ p → Empty.rec (h (forget x p))) (λ p → p) (fst coordinate x) refl

private module SeventeenSevenHopfBound where
  -- The class 2ζ′ lies in the preceding suspension kernel and reads
  -- 2ζ under H₆. Thus only involutions of stem eleven can occur as
  -- H₇ on a 4-torsion group.

  open import Cubical.Data.Int.Base using (pos)
  import Cubical.HITs.PropositionalTruncation as T
  open import StemThree.TwoPrimaryReadout using (multiply)

  private module CyclicBoundaryEstimate where
    -- For a boundary out of a cyclic group, test one point in its
    -- image. The test can be performed before an auxiliary comparison
    -- whose kernel is killed by the detector up to an odd scalar.
    open import Cubical.Foundations.Equiv using (invEq)
    open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-comm)
    open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.Cyclic120 using (module Chart)
    open import ThreeByThree using (Period)
    open IsGroupHom

    module At {G X W : Group₀} (n : ℕ) (e : GroupEquiv (ℤGroup/ suc n) G)
      (d : GroupHom G W) (i : GroupHom X W) (q : GroupHom X G)
      (m : ℕ) (kernel : (x : fst X) → isInKer i x → Period m G (fst q x)) where
      module A = Chart n G e using (generates; generator)
      private
        module B = GroupStr (snd G)
        multiple : (x : fst G) → ℕ
        multiple x = fst (invEq (fst e) x)

        commute : (v : fst G) (a b : ℕ) → pos a ℤ[ G ]· (pos b ℤ[ G ]· v) ≡ pos b ℤ[ G ]· (pos a ℤ[ G ]· v)
        commute v a b = sym (multiply G v a b) ∙ cong (λ j → pos j ℤ[ G ]· v) (·-comm a b)
          ∙ multiply G v b a

        abstract
          vanishing : (y : fst G) → isInKer d y → (z : fst G) → isInKer d (pos (multiple y) ℤ[ G ]· z)
          vanishing y t z = cong (fst d)
            (cong (pos (multiple y) ℤ[ G ]·_) (sym (A.generates z))
              ∙ commute A.generator (multiple y) (multiple z)
              ∙ cong (pos (multiple z) ℤ[ G ]·_) (A.generates y))
            ∙ homPresℤ· d y (pos (multiple z)) ∙ cong (pos (multiple z) ℤ[ W ]·_) t
            ∙ rUnitℤ· W _

      abstract
        test : (x : fst X) (k : ℕ) → fst q x ≡ pos k ℤ[ G ]· A.generator → isInIm d (fst i x) →
          (y : fst G) → isInKer d y → Period m G (pos k ℤ[ G ]· y)
        test x k p h y t = T.rec (B.is-set _ _) (λ { (z , a) →
          cong (pos m ℤ[ G ]·_)
            (cong (pos k ℤ[ G ]·_) (sym (A.generates y))
              ∙ commute A.generator k (multiple y)
              ∙ cong (pos (multiple y) ℤ[ G ]·_) (sym p)
              ∙ sym (homPresℤ· q x (pos (multiple y))))
          ∙ kernel (pos (multiple y) ℤ[ X ]· x)
            (homPresℤ· i x (pos (multiple y)) ∙ cong (pos (multiple y) ℤ[ W ]·_) (sym a)
              ∙ sym (homPresℤ· d z (pos (multiple y))) ∙ vanishing y t z) }) h

  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (inverse)
  open import ThreeByThree using (send; Period)
  open import RelativeMultiple using (Killed)
  open import SixteenSixExact using (A₆)
  open import SixteenSixDouble using (E₆)
  open import SixteenSelectedSection using (ζ′; H₆; hopf)
  open import SixteenSevenAxis using (module Cup)
  open import SixteenFromFive using (exponent)
  open import ElevenStability using (eleven)
  open import SeventeenEighthPassage using (A₇)
  open import SeventeenSevenAxis using (H₇; upper)
  open import MuProduct using (Eleven)
  open import SevenFibreHopf using (H)
  open import RimProjection using (complete)
  open import ChosenCharts using (C; module All)
  import SevenRestriction as R
  import SelectedJamesPairs
  import LoopHopf
  import SixBinaryHalves
  import BinaryBoundaryTest

  open IsGroupHom

  chart : GroupEquiv (C 504) Eleven
  chart = compGroupEquiv (All.twenty-two-eleven complete) eleven

  private
    module James = SelectedJamesPairs.At.With 4 R.encode R.one R.u R.letter using (module Value)
    module Chosen = James.Value isSetGroupHom (λ h _ → H h 22) using (possible)
    module L = LoopHopf.Between (S₊∙ 6) (S₊∙ 12) using (module Source; module Target; module With)
    module V = L.Target 22 using (adj; down; up)
    module A = L.Source 21
    module B = GroupStr (snd Eleven)
    g = compGroupHom H₆ (GroupEquiv→GroupHom eleven)
    w = pos 2 ℤ[ A₆ ]· ζ′

    abstract
      dies : isInKer E₆ w
      dies = homPresℤ· E₆ ζ′ (pos 2) ∙ exponent _

    module At (h : Cup.James) (p : Cup.Agreement R.encode R.u h) where
      module J = SixBinaryHalves.On h p using (module D; divide)
      module K = L.With h J.D.j (λ _ → refl) 21 using (module F; include; lower)
      module F = K.F
      i = K.include
      d = compGroupHom V.down (F.B→fib 21)
      module Read = BinaryBoundaryTest.At.Read i J.divide (π'-comm 22 {A = S₊∙ 13}) g 63 3 upper
        using (kernel)
      module Estimate = CyclicBoundaryEstimate.At 503 chart d i g 63 Read.kernel using (test)

      abstract
        hit : isInIm d (fst i w)
        hit = T.map (λ { (v , t) → fst V.up v ,
          cong (fst (F.B→fib 21)) (Iso.ret (fst V.adj) v) ∙ t })
          (F.Ker-fib→A⊂Im-B→fib 21 (fst i w) (K.lower w ∙ cong (fst A.down) dies ∙ pres1 (snd A.down)))

        following : (x : fst A₇) → isInKer d (fst (H h 22) x)
        following x = F.Im-A→B⊂Ker-B→fib 21 _
          T.∣ fst (L.Source.down 22) x , sym (Iso.ret (fst V.adj) _) ∣₁

        bound : (x : fst A₇) → Period 63 Eleven (pos 2 ℤ[ Eleven ]· fst (H h 22) x)
        bound x = Estimate.test w 2 (homPresℤ· g ζ′ (pos 2)
          ∙ cong (pos 2 ℤ[ Eleven ]·_) (cong (fst (fst eleven)) hopf)) hit _ (following x)

  abstract
    restrict : (x : fst A₇) → Period 4 A₇ x → Period 2 Eleven (fst H₇ x)
    restrict x t = sym (snd (inverse 2 63 1 31 refl) Eleven _
      (sym (multiply Eleven (fst H₇ x) 2 2) ∙ send {n = 4} H₇ x t)) ∙ B.·IdR _
      ∙ T.rec (S.squash₂ _ _) (λ { (h , p , q) →
        cong (λ j → pos 63 ℤ[ Eleven ]· (pos 2 ℤ[ Eleven ]· fst j x)) q ∙ At.bound h p x }) Chosen.possible

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone)
import Cubical.Data.Sum.Base as Sum
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (Period)
open import RelativeMultiple using (Killed)
open import StemThree.TwoPrimaryReadout using (multiply)
open import EightLetterComparison using (James; Agreement; extension)
open import SeventeenEighthPassage using (A₇; A₈; A₉; Y; E₇; E₈; E²)
open import SeventeenEightKernel using (r; ret; module At)
open import SeventeenSevenAxis using (H₇; v; read)
open SeventeenSevenHopfBound using (restrict; chart)
open import GeneratedFrames using (Generated)
open import MuProduct using (Eleven)

import ElevenOrderEight
import TenthComplete as Ten

c = π'-comm 22 {A = S₊∙ 7}
V = Group→AbGroup A₇ c
module M = BinaryRetractBound.At V
private module A = GroupStr (snd A₇)

module Given (gen : Generated V) (odd : M.Odd) (two : Killed 2 A₉) where
  private
    module Step (h : James) (p : Agreement h) where
      open At h p using (module J)
      abstract
        top : (x : fst A₇) → isInKer J.i (pos 3 ℤ[ A₈ ]· (pos 4 ℤ[ A₈ ]· fst E₇ x))
        top x = cong (fst J.i) (sym (multiply A₈ (fst E₇ x) 3 4)
          ∙ multiply A₈ (fst E₇ x) 6 2)
          ∙ J.six (Chart.period 5 Y (Ten.stable 5)) (pos 2 ℤ[ A₈ ]· fst E₇ x)
            (homPresℤ· E₈ (fst E₇ x) (pos 2) ∙ two _)
      module Bound = M.Along E₇ r ret J.i J.Half.divide 2 1 top

  abstract
    four : Killed 4 A₇
    four x = T.rec (S.squash₂ _ _) (λ { (h , p) → Step.Bound.bound h p gen odd x }) extension

    restricts : (x : fst A₇) → Period 2 Eleven (fst H₇ x)
    restricts x = restrict x (four x)

  module Bit = CyclicInvolutionReading.At (π'-comm 22 {A = S₊∙ 13}) 251 503 refl chart H₇ restricts
  open Bit public using (coordinate)

  abstract
    mark : fst coordinate v ≡ fone
    mark = Bit.mark v (λ t → ElevenOrderEight.nonzero (sym read ∙ t))

  private
    module Test (h : James) (p : Agreement h) where
      open At h p using (module K; module Axis; module J)
      module R = K.Read c r 1 2 four using (agree; kernel)

      abstract
        agree : (x y : fst A₇) → fst J.i (fst E₇ x) ≡ fst J.i (fst E₇ y) → x ≡ y
        agree x y q = sym (ret x) ∙ sym (A.·IdR _) ∙ R.agree (fst E₇ x) (fst E₇ y) q
          ∙ A.·IdR _ ∙ ret y

        cancel : (x : fst A₇) → isInKer H₇ x → isInKer E² x → x ≡ 1π' 24
        cancel x t q = T.rec (S.squash₂ _ _) (Sum.rec
          (λ z → odd 1 x (sym (homPresℤ· r (fst E₇ x) (pos 3)
            ∙ cong (pos 3 ℤ[ A₇ ]·_) (ret x)) ∙ sym (A.·IdR _) ∙ R.kernel (pos 3 ℤ[ A₈ ]· fst E₇ x) z))
          (λ z → Empty.rec (ElevenOrderEight.nonzero
            (sym read ∙ cong (fst H₇) (sym (agree (pos 3 ℤ[ A₇ ]· x) v
              (cong (fst J.i) (homPresℤ· E₇ x (pos 3)) ∙ z)))
              ∙ homPresℤ· H₇ x (pos 3) ∙ cong (pos 3 ℤ[ Eleven ]·_) t ∙ rUnitℤ· Eleven _))))
          (Axis.cases (fst E₇ x) (J.previous (fst E₇ x) q))

  abstract
    cancel : (x : fst A₇) → isInKer coordinate x → isInKer E² x → x ≡ 1π' 24
    cancel x t q = T.rec (S.squash₂ _ _) (λ { (h , p) → Test.cancel h p x (Bit.forget x t) q }) extension
