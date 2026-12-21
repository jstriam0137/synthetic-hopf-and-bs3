{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenOddKernels where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isInjective; isMono; isSurjective; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import BinaryExponent using (times; cancel; coprime)
open IsGroupHom

open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.ClassicalLow using (first)
open import StableSecond using (second-stem)
open import LowProducts using (module StableRight)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate)
open import StemSeven.JamesReading using (module M)
open import ThirteenCyclicDescent using (module Transfer)
open import ThirteenJames hiding (low; high)
open import ThirteenColumns using (module D₁₁; module D₁₂; module D₁₃; module W₁₁)
open import FiveSuspensionReflection using (module Degree)
import SquareOrder
import ThirteenDescent as D
import JamesBinaryDescent as J
import FourteenParity as H
import ThirteenKernel as K
import ThirteenFive as F
import ThirteenSeven as S
import SixthReflection as R

private
  module A = Degree 16
  module Along = Transfer.Along (idGroupHom {G = F.A}) (λ x → T.∣ x , refl ∣₁)
  module V = GroupStr (snd F.A)

  abstract
    lift-four : (x : fst F.A) → isInIm A.E₄ (pos 256 ℤ[ F.A ]· x)
    lift-four x = T.rec T.squash₁ (λ { (v , t) → T.map (λ { (w , q) →
      w , sym (M.InDegree.realize-bottom 16 w)
        ∙ cong (fst Along.r) q ∙ homPresℤ· Along.r v (pos 64)
        ∙ cong (pos 64 ℤ[ F.A ]·_) t ∙ sym (multiply F.A x 64 4) }) (J.descend v) })
        (Along.lifted x)

    low : (x : fst F.A) → isInKer A.E₅ x → Period 512 F.A x
    low x p = T.rec (V.is-set _ _) (λ { (v , t) →
      multiply F.A x 2 256 ∙ cong (pos 2 ℤ[ F.A ]·_) (sym t)
      ∙ A.kernel v (cong (fst A.E₅) t ∙ homPresℤ· A.E₅ x (pos 256)
          ∙ cong (pos 256 ℤ[ R.A ]·_) p ∙ rUnitℤ· R.A (pos 256)) }) (lift-four x)

    square : (v : fst (Stem.G 3 16)) → Period 2 A₁₁ (fst D₁₁.attaching v)
    square = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      let f = StableRight.precompose 3 16 u (S₊∙ 11)
      in sym (homPresℤ· f ST.∣ W₁₁.W.w ∣₂ (pos 2))
         ∙ cong (fst f) (SquareOrder.OddSquare.On.twice 8 50 refl) ∙ pres1 (snd f)

    middle : (x : fst A₁₁) → isInKer E₁₁ x → Period 2 A₁₁ x
    middle x p = T.rec (ST.squash₂ _ _) (λ { (v , t) →
      cong (pos 2 ℤ[ A₁₁ ]·_) (sym t) ∙ square v }) (D₁₁.preimage (7 , refl) (6 , refl) x p)

    high : (x : fst A₁₂) → isInKer E₁₂ x → Period 2 A₁₂ x
    high x p = T.rec (ST.squash₂ _ _) (λ { (v , t) →
      cong (pos 2 ℤ[ A₁₂ ]·_) (sym t)
        ∙ send {n = 2} D₁₂.attaching v (Chart.period 1 _ (second-stem 19) v) })
        (D₁₂.preimage (9 , refl) (8 , refl) x p)

    last : (x : fst A₁₃) → isInKer (iterate 25 12 2) x → Period 2 A₁₃ x
    last x p = T.rec (ST.squash₂ _ _) (λ { (v , t) →
      cong (pos 2 ℤ[ A₁₃ ]·_) (sym t)
        ∙ send {n = 2} D₁₃.attaching v (Chart.period 1 _ (first 22) v) })
        (D₁₃.preimage (11 , refl) (10 , refl) x (H.cancel x p))

Reflect : {G : Group₀} → GroupHom G Stable → Type₀
Reflect {G} f = (r : ℕ) (x : fst G) → Period (suc (2 · r)) G x → isInKer f x →
  x ≡ GroupStr.1g (snd G)

private
  abstract
    test : {G : Group₀} (f : GroupHom G Stable) (k : ℕ)
      → ((x : fst G) → isInKer f x → Period (2 ^ k) G x) → Reflect f
    test {G} f k bound r x t p = coprime G r k x t (bound x p)

    step : {G B : Group₀} (f : GroupHom G B) (h : GroupHom B Stable) (k : ℕ)
      → ((x : fst G) → isInKer f x → Period (2 ^ k) G x) → Reflect h → Reflect (compGroupHom f h)
    step {G} f h k bound next r x t p = coprime G r k x t
      (bound x (next r (fst f x) (send {n = suc (2 · r)} f x t) p))

six : Reflect F.above
six = test F.above 2 F.kernel
five : Reflect F.stabilize
five = step A.E₅ F.above 9 low six
seven : Reflect S.stabilize
seven = test S.stabilize 1 S.two
eight : Reflect (iterate 20 7 7)
eight = test (iterate 20 7 7) 1 S.two-eight
nine : Reflect K.rise
nine = test K.rise 1 K.two
ten : Reflect (iterate 22 9 5)
ten r x t p = T.rec (ST.squash₂ _ _) (λ { (v , q) → sym q
  ∙ cong (fst E₉) (nine r v (D.nine-mono _ (homPresℤ· E₉ v (pos (suc (2 · r)))
    ∙ cong (pos (suc (2 · r)) ℤ[ A₁₀ ]·_) q ∙ t)) (cong (fst (iterate 22 9 5)) q ∙ p))
  ∙ pres1 (snd E₉) }) (D.nine x)
thirteen : Reflect (iterate 25 12 2)
thirteen = test (iterate 25 12 2) 1 last
twelve : Reflect (iterate 24 11 3)
twelve = step E₁₂ (iterate 25 12 2) 1 high thirteen
eleven : Reflect (iterate 23 10 4)
eleven = step E₁₁ (iterate 24 11 3) 1 middle twelve

open import Cubical.Data.Int using (abs; ·lCancel; ℤ)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (ℤ·≡·)
abstract
  fourteen : Reflect E₁₄
  fourteen r x t p = H.Detect.distinguishes x _
    (·lCancel m (fst H.H x) (pos 0)
      (ℤ·≡· m (fst H.H x) ∙ sym (homPresℤ· H.H x m)
        ∙ cong (fst H.H) t ∙ pres1 (snd H.H)
        ∙ sym (rUnitℤ· ℤGroup m) ∙ sym (ℤ·≡· m (pos 0)))
      (λ a → snotz (cong abs a))) (pres1 (snd H.H))
    (p ∙ sym (pres1 (snd E₁₄)))
    where
    m : ℤ
    m = pos (suc (2 · r))
