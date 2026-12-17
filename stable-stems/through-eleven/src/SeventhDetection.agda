{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhDetection where

private
  module JamesTwoFourth where
    -- A quadruple in the image of E₂ vanishes. The first James invariant
    -- kills every double. Lifting that double to the first fibre and
    -- taking its boundary in the second gives an element killed by two.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as S
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isMono)
    open import Cubical.Algebra.Group.MorphismProperties using
      (isInjective→isMono; compGroupEquiv; GroupIso→GroupEquiv; invGroupIso)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import SevenFibreHopf using (module Adj)
    open import MuClassification using (twelve-two)
    open import LowClassification using (thirteen-five)
    open import FourthIntersection using (Div)
    open import FibreCohomology using (down)
    open import JamesTwoInjective using (E₂)
    import JamesTwoInjective as Previous
    import JamesColumnFourteen as Column
    import StemSeven.RimRunJames as Pairs
    import NineJamesFour as Four
    import JamesTest
    import JamesConnectivity
    import LoopCancellation

    A₃ = π'Gr 12 (S₊∙ 3)
    private
      open IsGroupHom
      module A = Adj (S₊∙ 2) 11
      module B = Adj (S₊∙ 4) 11
      module Two = Chart 1 (π'Gr 11 (Ω (S₊∙ 5)))
        (compGroupEquiv thirteen-five (GroupIso→GroupEquiv (invGroupIso B.adj)))
      U = Column.BottomTwelve
      R = π'Gr 11 (Ω (S₊∙ 3))

      abstract
        binary : (x : fst U) → pos 2 ℤ[ U ]· x ≡ 1π' 12
        binary x = T.rec (S.squash₂ _ _) (λ e →
          Four.Mark.exponent U (fst (fst e) ((1 , tt) , (0 , tt))) (e , refl) x) twelve-two

    module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
      module M = Column.On h p
      module F = M.F
      module G = M.G
      private
        module D = Previous.On h p
        module K = LoopCancellation.For G.fib (JamesConnectivity.On.connected-four h p) 9
          (λ a two → down a 12 (M.acyclic a two))
        V = π'Gr 11 F.fib
        H = F.A→B 11
        i = F.fib→A 11
        j = G.A→B 11
        d = G.B→fib 10
        mono : isMono i
        mono = isInjective→isMono i D.faithful

        abstract
          twice : (y : fst R) → isInIm i (pos 2 ℤ[ R ]· y)
          twice y = F.Ker-A→B⊂Im-fib→A 11 _ (homPresℤ· H y (pos 2) ∙ Two.period (fst H y))

          recover : (x : fst U) (v : fst V) → pos 2 ℤ[ V ]· v ≡ fst j x → x ≡ 1π' 12
          recover x v t = M.injective₁₂ binary x (sym t ∙ T.rec (S.squash₂ _ _)
            (λ { (z , e) → cong (pos 2 ℤ[ V ]·_) (sym e) ∙ sym (homPresℤ· j z (pos 2))
              ∙ cong (fst j) (binary z) ∙ pres1 (snd j) })
            (G.Ker-B→fib⊂Im-A→B 10 v (K.cancel (fst d v)
              (sym (homPresℤ· d v (pos 2)) ∙ cong (fst d) t
                ∙ G.Im-A→B⊂Ker-B→fib 10 (fst j x) T.∣ x , refl ∣₁))))

          four : (x : fst U) (y : fst R) → pos 4 ℤ[ R ]· y ≡ fst i (fst j x) → x ≡ 1π' 12
          four x y r = T.rec (S.squash₂ _ _) (λ { (v , t) → recover x v
            (mono {pos 2 ℤ[ V ]· v} {fst j x} (homPresℤ· i v (pos 2) ∙ cong (pos 2 ℤ[ R ]·_) t
              ∙ sym (multiply R y 2 2) ∙ r)) }) (twice y)

      abstract
        no-four : (x : fst U) → Div A₃ 4 (fst E₂ x) → x ≡ 1π' 12
        no-four x = T.rec (S.squash₂ _ _) (λ { (y , r) → four x (fst A.down y)
          (sym (homPresℤ· A.down y (pos 4)) ∙ cong (fst A.down) (r ∙ sym (D.triangle x))
            ∙ Iso.ret (fst A.adj) (fst i (fst j x))) })

    abstract
      no-four : (x : π' 12 (S₊∙ 2)) → Div A₃ 4 (fst E₂ x) → x ≡ 1π' 12
      no-four x r = T.rec (S.squash₂ _ _) (λ { (h , p) → On.no-four h p x r }) Pairs.extension

-- E⁵ is injective on π₁₂(S²). Composing first with the complex
-- Hopf projection places the two known axes of π₁₂(S³) in π₁₇(S⁷).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
import Cubical.Data.Nat
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isInjective; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SuspensionComposition using (iterate)
open import TenthSuspensions using (A)
open import ThreeImage using (bottom; E₂)
open import TenthDescent using (E₅)
open import MuClassification using (twelve-two; Candidate; module Candidate; module Charts; with-representative)
import NineGeometricKernel as K
import NineJamesFour as Four
import HopfFaithful
import FourthInjection
import FifthInjection
import SixthInjection

open IsGroupHom
B = π'Gr 11 (S₊∙ 3)
up = iterate 11 1 5
lifted = compGroupHom bottom (iterate 12 2 4)

private
  binary : (x : fst (A 2)) → pos 2 ℤ[ A 2 ]· x ≡ 1π' 12
  binary x = T.rec (S.squash₂ _ _) (λ e →
    Four.Mark.exponent (A 2) (fst (fst e) ((1 , tt) , (0 , tt))) (e , refl) x) twelve-two

  stage : (n : Cubical.Data.Nat.ℕ) (x : fst (A 2)) →
    pos 2 ℤ[ π'Gr (n Cubical.Data.Nat.+ 11) (S₊∙ (Cubical.Data.Nat.suc (n Cubical.Data.Nat.+ 1))) ]· fst (iterate 11 1 n) x ≡
      GroupStr.1g (snd (π'Gr (n Cubical.Data.Nat.+ 11) (S₊∙ (Cubical.Data.Nat.suc (n Cubical.Data.Nat.+ 1)))))
  stage n x = sym (homPresℤ· (iterate 11 1 n) x (pos 2))
    ∙ cong (fst (iterate 11 1 n)) (binary x) ∙ pres1 (snd (iterate 11 1 n))

abstract
  injective : isInjective up
  injective x p = JamesTwoFourth.no-four x (FourthInjection.divisible (fst E₂ x)
    (stage 1 x) (FifthInjection.injective (fst (iterate 11 1 3) x)
      (SixthInjection.injective (fst (iterate 11 1 4) x) (stage 4 x) p)))

  faithful : isInjective lifted
  faithful x p = HopfFaithful.At.injective 10 x (injective _ p)

  mono : isMono lifted
  mono = isInjective→isMono lifted faithful

  two : (x : fst B) → pos 2 ℤ[ A 7 ]· fst lifted x ≡ 1π' 17
  two x = stage 5 (fst ThreeImage.η₂ x)

  first : ¬ (fst lifted K.b ≡ 1π' 17)
  first p = K.survives (faithful _ p)

module On (c : Candidate) where
  m = S.∣ Candidate.μ₃ c ∣₂
  private
    t = fst (with-representative c)
    e = Charts.twelve-three t
    index = invEq (fst e)
    i j o : fst MuClassification.K
    i = (0 , tt) , (1 , tt)
    j = (1 , tt) , (0 , tt)
    o = (0 , tt) , (0 , tt)

  abstract
    second : ¬ (fst lifted m ≡ 1π' 17)
    second p = fzero≠fone {k = 0} (cong snd (sym (retEq (fst e) o)
      ∙ cong index (pres1 (snd e) ∙ sym (faithful m p) ∙ sym (snd (with-representative c)))
      ∙ retEq (fst e) i))

    distinct : ¬ (fst lifted m ≡ fst lifted K.b)
    distinct p = fzero≠fone {k = 0} (cong fst (sym (retEq (fst e) i)
      ∙ cong index (snd (with-representative c) ∙ mono {x = m} {y = K.b} p ∙ sym (Charts.mark t))
      ∙ retEq (fst e) j))
