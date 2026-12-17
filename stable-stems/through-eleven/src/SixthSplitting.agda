{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthSplitting where

-- A lift of [ι₉,ι₉]ν₁₇ with double [ι₆,ι₆]ν₁₁² generates the entire
-- kernel of stabilization. Every lift of a stable generator splits it.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (image-two-candidates)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import CyclicStabilization using (module Composite; module Cyclic)
open import ThreeByThree using (send; Period)
open import SuspensionComposition using (iterate)
open import EleventhDescent using (B; E₅)
open import ZetaImage using (rise)
open import SixthCriterion using (wν²)
open import SixNuLift public using (Choice; exists)
open import NineNu using (wν; to-stable)
open import ElevenStability using (Stable; onto)
import ElevenSevenKernel
import SixthNonzero
import ElevenLowExponent
import ElevenComplete as C
open IsGroupHom

up = iterate 16 5 7
Factors = DirProd (ℤGroup/ 4) (ℤGroup/ 504)

private
  module X = GroupStr (snd B)
  module Stages = Composite rise to-stable

  abstract
    inner : Bound 2 (Ker rise)
    inner l u = T.map (λ { (c , p) → c , λ i j r → kerGroup≡ rise (p i j r) })
      (image-two-candidates (λ (x : Ker rise) → fst x) (1π' 17) wν²
        (λ x → transport (SixthCriterion.kernel (fst x))
          (ElevenSevenKernel.injective _ (snd x))) l u)

    outer : Bound 2 (Ker to-stable)
    outer l u = T.map (λ { (c , p) → c , λ i j r → kerGroup≡ to-stable (p i j r) })
      (image-two-candidates (λ (x : Ker to-stable) → fst x) (1π' 20) wν
        (λ x → NineNu.kernel (fst x) (snd x)) l u)

    small : Bound 4 (Ker up)
    small = Stages.bound outer inner

    order : Period 2 B wν²
    order = cong (pos 2 ℤ[ B ]·_) (sym SixthNonzero.marked)
      ∙ send {n = 2} E₅ SixthNonzero.lift SixthNonzero.order

    dies : isInKer to-stable wν
    dies = cong (fst (iterate 20 9 3)) NineNu.killed ∙ pres1 (snd (iterate 20 9 3))

module With (c : Choice) where
  b = fst c
  private
    abstract
      killed : isInKer up b
      killed = cong (fst to-stable) (fst (snd c)) ∙ dies

      four : Period 4 B b
      four = multiply B b 2 2 ∙ cong (pos 2 ℤ[ B ]·_) (snd (snd c)) ∙ order

    module K = Cyclic (π'-comm 15 {A = S₊∙ 6}) up 3 b four killed small (2 , tt) tt
      (λ p → SixthNonzero.nonzero (sym (snd (snd c)) ∙ p))

  open K public using (kernel)

  module At (d : C.Candidate) (w : C.Root) (g : fst B)
    (q : fst up g ≡ C.generator d w) where
    private
      e = C.chart d w
      module D = Chart 503 Stable e
      module M = Generated B g 503 (ElevenLowExponent.six g)
      abstract
        projects : (i : Fin 504) → fst up (M.map i) ≡ fst (fst e) i
        projects i = homPresℤ· up g (pos (fst i))
          ∙ cong (pos (fst i) ℤ[ Stable ]·_) (q ∙ sym (C.one d w))
          ∙ cong (λ j → pos (fst j) ℤ[ Stable ]· D.generator) (sym (retEq (fst e) i))
          ∙ D.generates (fst (fst e) i)

    chart : GroupEquiv Factors B
    chart = K.Section.chart M.hom e projects

    abstract
      first : fst (fst chart) ((1 , tt) , (0 , tt)) ≡ b
      first = X.·IdR _ ∙ X.·IdR _

      twice : fst (fst chart) ((2 , tt) , (0 , tt)) ≡ wν²
      twice = X.·IdR _ ∙ snd (snd c)

      last : fst (fst chart) ((0 , tt) , (1 , tt)) ≡ g
      last = X.·IdL _ ∙ X.·IdR _

  split : T.∥ GroupEquiv Factors B ∥₁
  split = T.rec T.squash₁ (λ d → T.rec T.squash₁ (λ w →
    T.map (λ { (x , q) → At.chart d w (fst E₅ x) q })
      (onto (C.generator d w))) C.roots) C.exists

classified : T.∥ GroupEquiv Factors B ∥₁
classified = T.rec T.squash₁ With.split exists
