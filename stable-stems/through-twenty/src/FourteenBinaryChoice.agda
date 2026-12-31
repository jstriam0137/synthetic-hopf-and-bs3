{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourteenBinaryChoice where

-- A single element of π₂₃(S⁹) with nonzero stable κ-coordinate
-- suffices. No order test, sign or choice of James map is required.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInKer)
open import ThreeByThree using (Period)

private module EightFourNormalization where
  -- A specified long generator of C₈ ⊕ C₄ and any element detected by
  -- a binary character vanishing there suffice to choose both axes.
  -- The fourth multiples decide whether to subtract the long generator.
  open import Cubical.Foundations.Equiv using (secEq)
  open import Cubical.Data.Sum as Sum using (_⊎_; isProp⊎)
  open import Cubical.Data.Sigma using (≡-×; _×_)
  open import Cubical.Data.Fin.Base using (fone; fzero)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.MorphismProperties using
    (GroupEquiv→GroupHom; invGroupEquiv)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import StemThree.FiniteFamilyBound using (ImageBound; Bound)
  open import DyadicPowers using (dyadic; natural)
  open import CyclicDyadic using (module Powers)
  open import CyclicDyadicPair using (Independent)
  open import EightFourChart using (module P; module Compare)
  open IsGroupHom

  private

    module X = GroupStr (snd P.C)

    abstract
      half : (u : fst P.C) → dyadic P.C 1 u ≡ X.1g →
        Σ[ v ∈ fst P.C ] dyadic P.C 1 v ≡ u
      half (i , j) p = (fst a , fst b) , ≡-× (snd a) (snd b)
        where
        a : Σ[ x ∈ fst P.A.C ] dyadic P.A.C 1 x ≡ i
        a = Sum.rec (λ r → fzero , sym r) (λ r → (2 , tt) , sym r) (P.A.classify i (cong fst p))
        b : Σ[ x ∈ fst P.B.C ] dyadic P.B.C 1 x ≡ j
        b = Sum.rec (λ r → fzero , sym r) (λ r → fone , sym r) (P.B.classify j (cong snd p))

  module At {G H : Group₀} (c : Comm G) (shape : T.∥ GroupEquiv P.C G ∥₁)
    (small : ImageBound 2 (pos 4 ℤ[ G ]·_)) (bound : Bound 32 (fst G))
    (χ : GroupHom G H) (binary : (u : fst H) → Period 2 H u)
    (a : fst G) (order : Period 8 G a) (live : ¬ Period 4 G a) (zero : isInKer χ a) where
    private
      module U = GroupStr (snd G)
      module V = GroupStr (snd H)
      two = Torsion.scale G c 2
      four = Torsion.scale G c 4
      module Test = Compare four small a live using (cases)

      abstract
        vanishes : (u : fst G) → Period 2 G u → isInKer χ u
        vanishes u t = T.rec (V.is-set _ _) (λ e →
          let l = GroupEquiv→GroupHom (invGroupEquiv e)
              r = GroupEquiv→GroupHom e
              v , p = half (fst l u) (sym (natural l 1 u) ∙ cong (fst l) (sym (Powers.read G 1 u) ∙ t)
                                    ∙ pres1 (snd l))
              path = sym (natural r 1 v) ∙ cong (fst r) p ∙ secEq (fst e) u
          in cong (fst χ) (sym path) ∙ natural χ 1 (fst r v) ∙ sym (Powers.read H 1 _) ∙ binary _) shape

        different : (y : fst G) → ¬ isInKer χ y → ¬ (dyadic G 2 a ≡ dyadic G 1 y)
        different y nz q = nz (sym (V.·IdR _) ∙ cong (fst χ y V.·_) (sym (presinv (snd χ) u
          ∙ cong V.inv dead ∙ GroupTheory.inv1g H)) ∙ sym (pres· (snd χ) y (U.inv u))
          ∙ vanishes (y U.· U.inv u) (pres· (snd two) y (U.inv u)
            ∙ cong₂ U._·_ (Powers.read G 1 y ∙ sym q ∙ sym (Powers.read G 1 u)) (presinv (snd two) u)
            ∙ U.·InvR _))
          where
          u : fst G
          u = dyadic G 1 a
          dead : isInKer χ u
          dead = pres· (snd χ) a a ∙ cong₂ V._·_ zero zero ∙ V.·IdR _

        decide : (y : fst G) → isInKer four y ⊎ (fst four y ≡ fst four a)
        decide y = T.rec (isProp⊎ (U.is-set _ _) (U.is-set _ _) (λ p q → live (sym q ∙ p)))
          (λ z → z) (Test.cases y)

      Good = Σ[ z ∈ fst G ] Period 4 G z × (¬ isInKer χ z)

      normalize : (y : fst G) → ¬ isInKer χ y → Good
      normalize y nz = Sum.rec (λ p → y , p , nz)
        (λ q → y U.· U.inv a ,
          pres· (snd four) y (U.inv a) ∙ cong₂ U._·_ q (presinv (snd four) a) ∙ U.·InvR _ ,
          λ r → nz (sym (V.·IdR _) ∙ cong (fst χ y V.·_) (sym (presinv (snd χ) a
            ∙ cong V.inv zero ∙ GroupTheory.inv1g H)) ∙ sym (pres· (snd χ) y (U.inv a)) ∙ r))
        (decide y)

    module From (y : fst G) (nz : ¬ isInKer χ y) where
      second = fst (normalize y nz)
      detected = snd (snd (normalize y nz))
      independent : Independent G 2 1 a second
      independent = (sym (Powers.read G 3 a) ∙ order) ,
        (sym (Powers.read G 2 second) ∙ fst (snd (normalize y nz))) ,
        (λ q → live (Powers.read G 2 a ∙ q)) ,
        (λ q → detected (vanishes second (Powers.read G 1 second ∙ q))) , different second detected
      module Basis = P.With G c a second independent using (chart; first; second)
      chart : GroupEquiv P.C G
      chart = Basis.chart bound
      first-axis : fst (fst chart) (fone , fzero) ≡ a
      first-axis = Basis.first
      second-axis : fst (fst chart) (fzero , fone) ≡ second
      second-axis = Basis.second

open import Cubical.Foundations.Equiv using (retEq; fiber)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone; fzero≠fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; compGroupHom; invGroupEquiv; GroupEquiv→GroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import FourteenthDescent using (A₉; Stable; rise; onto)
open import FourteenthOctonion using (A₇; from-seven; mark)
open import FourteenthHopfAxis using (axis; killed)
open import FourteenOctonionKernel using (σ²₉)
open import FourteenSixComplete using (seven)
open import SevenBinaryBound using (Binary; include; comm; exponent; small; module Eight)
open import SevenBinaryChart using (first; marked)
open import NineBinaryInput using (up; injective)
open import NineBinaryChart using (compare)
open import SevenRestriction using (encode; u; letter; one)
open import EighthClassification using (Klein)
import FourteenStable as Stable14
import FourteenFifthBounds
import JamesCupLift
import NineBinaryInput
import SevenBinaryBound
import SevenThirdChart
import DeltaWhitehead
import EightFourChart as Shape
module Normalize = EightFourNormalization using (module At)
import TwoCosetCoordinates as Cosets
open IsGroupHom

Bit = ℤGroup/ 2
private
  snd-bit : GroupHom Klein Bit
  snd-bit = snd , makeIsGroupHom (λ _ _ → refl)
  project = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv Stable14.chart)) snd-bit
  eight = Torsion.scale A₉ (π'-comm 21 {A = S₊∙ 9}) 8
  module Top = SevenThirdChart.At FourteenFifthBounds.nine using (killed)
  module Data = NineBinaryInput.At exponent Top.killed
  module Cup = JamesCupLift.At 4 using (extension)

κ-bit = compGroupHom rise project
read = compGroupHom up κ-bit

private
  abstract
    order : Period 8 Binary first
    order = kerGroup≡ Eight.scale (homPresℤ· include first (pos 8) ∙ snd first)

    maximal : ¬ Period 4 Binary first
    maximal t = seven (multiply A₇ axis 4 3 ∙ sym (homPresℤ· include first (pos 4)) ∙ cong fst t)

    long : ¬ isInKer eight σ²₉
    long t = maximal (injective _ (sym compare ∙ t))

    short : (v : fst Binary) → isInKer eight (fst up v)
    short v = sym (homPresℤ· up v (pos 8)) ∙ cong (fst up)
      (kerGroup≡ Eight.scale (homPresℤ· include v (pos 8) ∙ snd v)) ∙ pres1 (snd up)

    first-zero : isInKer read first
    first-zero = cong (fst project) (homPresℤ· from-seven axis (pos 3)
      ∙ cong (pos 3 ℤ[ Stable ]·_) killed ∙ rUnitℤ· Stable (pos 3)) ∙ pres1 (snd project)

    square-zero : isInKer κ-bit σ²₉
    square-zero = cong (fst project) (mark ∙ sym Stable14.square)
      ∙ cong snd (retEq (fst Stable14.chart) (fone , fzero))

    bound : Bound 32 (fst Binary)
    bound = T.rec (isPropBound 32 _) (λ { (h , p) → SevenBinaryBound.At.bound h p })
      (Cup.extension encode one u letter)

  module Extract = Cosets.Along up (isInjective→isMono up injective) σ²₉ eight short long
    using (module Via; read)

  abstract
    same : (v : Fin 2 × fst Binary) → Extract.read v ≡ Data.V.read v
    same ((0 , _) , x) = refl
    same ((1 , _) , x) = refl
    same ((2 , ()) , x)

    cover : (z : fst A₉) → T.∥ fiber Extract.read z ∥₁
    cover z = T.map (λ { (w , t) → let v , r = Data.cover w in v , same v ∙ r ∙ t })
      (DeltaWhitehead.eight z)

  bit-two : (x : fst Bit) → Period 2 Bit x
  bit-two = ℤ/2-elim {A = Period 2 Bit} refl refl
  module N = Normalize.At comm (T.map fst (marked seven)) small bound read bit-two first order maximal first-zero
    using (module From)

module Descent = Extract.Via cover using (component; factor)

Choice = Σ[ x ∈ fst A₉ ] ¬ isInKer κ-bit x

abstract
  exists : T.∥ Choice ∥₁
  exists = T.map (λ { (x , t) → x , λ e → fzero≠fone {k = 0}
    (sym e ∙ cong (fst project) (t ∙ sym Stable14.kappa)
      ∙ cong snd (retEq (fst Stable14.chart) (fzero , fone))) }) (onto Stable14.κ)

module From (choice : Choice) where
  private
    v = Descent.component (fst choice)
    seen : ¬ isInKer read v
    seen p = snd choice (sym (Descent.factor κ-bit square-zero (fst choice)) ∙ p)
    module M = N.From v seen using (chart; detected; first-axis; second; second-axis)

  second : fst Binary
  second = M.second

  chart : GroupEquiv Shape.P.C Binary
  chart = M.chart

  abstract
    first-mark : fst (fst chart) (fone , fzero) ≡ first
    first-mark = M.first-axis
    second-mark : fst (fst chart) (fzero , fone) ≡ second
    second-mark = M.second-axis
    detected : ¬ isInKer read second
    detected = M.detected
