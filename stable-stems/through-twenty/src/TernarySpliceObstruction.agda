{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernarySpliceObstruction where

-- Detect α₄ by the Moore extension square. If every lift t
-- satisfies tα₁ = 0, the ambiguity of ⟨iα₂,3,α₂⟩ is invisible
-- modulo three. Its value would be U times a triple, whereas
-- the square gives the nontrivial image of α₄.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import ThreeByThree using (send; Period)
open import SuspendedClasses using (pointed)
open import HigherStems.TodaNullVariation using (module SameLeftClass)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
open IsGroupHom
open S using (∣_∣₂)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import TernarySplice using (Letters; A; F; H; K; C; L; Z; module High)
open import TernarySpliceKernel using (P; U)
open import MooreThirteen using (M; inc)
import StemSeven.EtaPre as Pre
import TodaCoset
import TodaNullFirst
import TernarySplice
import TernarySpliceReading
import TernarySpliceKernel
import TernaryFourthTest
import Cubical.Data.Empty as Empty

Y = π'Gr 27 M
i = π'∘∙Hom 27 inc
Triple = (x : fst L) → Period 3 L x → T.∥ Σ[ y ∈ fst L ] pos 3 ℤ[ L ]· y ≡ x ∥₁
Two = (x : fst (π'Gr 27 (S₊∙ 20))) → Period 2 (π'Gr 27 (S₊∙ 20)) x

module At (u : Letters) where
  open Letters u
  private module A₁ = TernarySpliceReading.At u using (module With; First; Live)
  module A₂ = TernarySpliceKernel.At u using (pre)
  module Right = Toda.Bracket (α 16) (α 19) (degree 26 3)
  J₂₁ = π'Gr 27 (S₊∙ 21)
  Raised : H → Type₀
  Raised h = Σ[ r ∈ Right.Candidate ] ∣ suspMap 26 h ∣₂ ≡ pos 80 ℤ[ J₂₁ ]· fst r

  Vanish = (t : fst P) → isInKer A₂.pre t

  module With {D : Group₀} (test : GroupHom Y D)
    (period : (x : fst Y) → Period 3 D (fst test x))
    (two : Two) (triple : Triple)
    (v : U) (kill : Period 3 (π'Gr 16 M) ∣ v ∣₂) where
    read = compGroupHom i test
    module Seed = TernaryFourthTest.At u read
    private
      module B = GroupStr (snd D)
      post = π'∘∙Hom 27 v

      abstract
        vanishes : (y : fst L) → fst post (fst High.E (pos 3 ℤ[ L ]· y)) ≡ 1π' 28
        vanishes = S.elim (λ _ → S.isSetPathImplicit) λ y →
          cong (fst post) (homPresℤ· High.E ∣ y ∣₂ (pos 3))
          ∙ homPresℤ· post _ (pos 3) ∙ send {n = 3} (Pre.With.At.by y M) ∣ v ∣₂ kill

        zero : (c : C) → Period 3 L ∣ c ∣₂ → fst post ∣ suspMap 26 c ∣₂ ≡ 1π' 28
        zero c p = T.rec (S.squash₂ _ _) (λ { (y , e) →
          cong (λ j → fst post (fst High.E j)) (sym e) ∙ vanishes y }) (triple ∣ c ∣₂ p)

    module On (h : H) (r : Raised h) (zero-pre : Vanish) where
      private
        module Q = TodaCoset.For (v ∘∙ α 12) (degree 19 3) h using (module Read; R; post; pre)
        module From = Natural.Post v (α 12) (degree 19 3) h using (member)
        module First = SameLeftClass (suspMap 18 b) (α 12) (degree 19 3) h using (member)

        abstract
          right : (x : fst Q.R) → fst test (fst Q.post x) ≡ B.1g
          right x = sym (B.·IdR _) ∙ cong (fst test (fst Q.post x) B.·_)
            (sym (send {n = 2} test _ (send {n = 2} Q.post x (two x)))) ∙ period _

          killed : (t : S₊∙ 21 →∙ M) → ∣ t ∘∙ α 16 ∣₂ ≡ 1π' 24
          killed t = cong (fst (π'∘∙Hom 23 t)) (sym (step 15)) ∙ zero-pre ∣ t ∣₂

          left : (x : fst P) → fst test (fst Q.pre x) ≡ B.1g
          left = S.elim (λ _ → isProp→isSet (B.is-set _ _)) λ t →
            let p = π'∘∙Hom 27 t
                z = fst p (fst (fst r))
                m = Natural.Post.member t (α 16) (α 19) (degree 26 3) _ (snd (fst r))
                live = T.rec (B.is-set _ _) (λ { (x , e) → cong (fst test) (sym e)
                  ∙ homPresℤ· test x (pos 3) ∙ period x })
                  (TodaNullFirst.Degree.divides (t ∘∙ α 16) (α 19) 3 (killed t) z m)
            in cong (fst test) (cong (fst p) (snd r) ∙ homPresℤ· p _ (pos 80))
              ∙ homPresℤ· test z (pos 80) ∙ cong (pos 80 ℤ[ D ]·_) live ∙ rUnitℤ· D (pos 80)

        module Read = Q.Read test left right using (independent)

      abstract
        evaluate : (f : F) → ∣ inc ∘∙ f ∣₂ ≡ ∣ v ∘∙ α 12 ∣₂ →
          (c : C) → Period 3 L ∣ c ∣₂ → Splice.C.Member h ∣ suspMap 26 c ∣₂ →
          (z : fst Z) → Toda.Bracket.Member f (degree 19 3) h z → isInKer read z
        evaluate f t c p m z n = Read.independent
          (_ , Move.member t _ (Natural.Post.member inc f (degree 19 3) h z n))
          (_ , From.member _ (First.member (step 11) _ m))
          ∙ cong (fst test) (zero c p) ∙ pres1 (snd test)
          where
          module Move = SameLeftClass (inc ∘∙ f) (v ∘∙ α 12) (degree 19 3) h

    module Given (span : TernaryFourthTest.Spans)
      (four₁₃ : isContr (fst (π'Gr 16 (S₊∙ 13))))
      (four₁₆ : isContr (fst (π'Gr 19 (S₊∙ 16))))
      (four₁₇ : isContr (fst (π'Gr 20 (S₊∙ 17))))
      (twelve : isContr (fst (π'Gr 27 (S₊∙ 16))))
      (seed : Seed.Seed) where
      private
        module S₀ = TernarySplice.Given u four₁₆ twelve using (splice)
        module S₁ = A₁.With four₁₆ four₁₃ four₁₇ two using (module Over; identifies)
        module S₂ = Seed.Given four₁₃ twelve span using (detects)

      abstract
        obstruct : (β : fst A) → A₁.First β → fst (π'∘∙Hom 19 inc) β ≡ ∣ v ∘∙ α 12 ∣₂ →
          (h : H) → Period 3 K ∣ h ∣₂ → Raised h → A₁.Live h → ¬ Vanish
        obstruct β first a₀ h p r live vanish = T.rec Empty.isProp⊥
          (λ { (f , c , z , j , w , m , l , n) →
            S₂.detects seed c (w , S₁.Over.detects h live c m) z n
              (On.evaluate h r vanish f
                (cong (fst (π'∘∙Hom 19 inc)) (S₁.identifies β first f j) ∙ a₀) c w m z l) })
          (S₀.splice h p)
