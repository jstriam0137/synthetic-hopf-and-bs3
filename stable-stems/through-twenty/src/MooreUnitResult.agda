{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreUnitResult where

-- The two small unstable groups determine the universal double.
-- On π₁₃(S⁶) the kernel of H₆ consists of doubles. On π₁₄(S⁷)
-- the fibre over η consists of elements not killed by two.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import SixBoundaryDetection using (module Test; module L)

private module MooreUnitWitness where
  -- Detect the nontrivial double of the Moore identity at a low
  -- James-Hopf test. If the double were null, a lift of η on the
  -- bottom sphere would extend over the Moore space, hence be 2-torsion.
  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
  open import Cubical.Data.Empty using (⊥; isProp⊥)
  open import Cubical.Data.Sum.Base as Sum using ()
  open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
  open import Cubical.Homotopy.Connected using (isConnectedFun; isConnectedFunSubtr; isConnectedΩ→)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StableStems.ClassicalLow using (first)
  open import SuspendedEtaChain using (η₃)
  open import SevenFibreHopf using (James)
  import HopfInvariantOne.Geometry.FiberSquareNaturality
  open import HopfKernel.AttachmentKernel using (post-injective)
  open import SuspendedClasses using (normalize)
  open import LowMooreAdjoint using (s)
  open import SuspendedCofiber using (module Exactness)
  open import SixBoundaryBasis using (triple; e; unit)
  open import LoopSquareNatural using (loop-ext)
  import DoubleBoundary as D
  import TripleJamesTest as J
  import MooreUnitPair as P
  import MooreUnitAction
  open ST using (∣_∣₂)

  private
    η = Stem.suspend 1 η₃
    module U = P.Base.Into (Ω (S₊∙ 6))
    module V = P.Base.Into (Ω (S₊∙ 11))
    module X = P.Base.Into (Ω (Ω (Ω (S₊∙ 7))))
    module Y = P.Base.Into (S₊∙ 10)

    abstract
      extend : T.∥ Σ[ g ∈ (P.M →∙ S₊∙ 10) ] ∣ g ∘∙ P.bottom ∣₂ ≡ ∣ η 7 ∣₂ ∥₁
      extend = T.rec T.squash₁ (λ { (v , t) → T.map
        (λ { (g , q) → g , cong Y.image q ∙ t }) (repr v) })
        (Y.extend ∣ η 7 ∣₂ (Chart.period 1 _ (first 7) _))
        where
        repr : (x : ST.∥ P.M →∙ S₊∙ 10 ∥₂) → T.∥ Σ[ g ∈ (P.M →∙ S₊∙ 10) ] ∣ g ∣₂ ≡ x ∥₁
        repr = ST.elim (λ _ → isProp→isSet T.squash₁) λ g → T.∣ g , refl ∣₁

      triple-η : s (s (s (η 7))) ≡ η 10
      triple-η = cong (λ z → s (s z)) (normalize 10 (η 7)) ∙ cong s (normalize 11 (η 8))
        ∙ normalize 12 (η 9)

  Reflects : L.James → Type₀
  Reflects k = (y : S₊∙ 12 →∙ Ω (S₊∙ 6)) → V.Divisible ∣ k ∘∙ y ∣₂ → U.Divisible ∣ y ∣₂

  module Over (h : James) (j : S₊∙ 6 →∙ fiber∙ h) (cj : isConnectedFun 17 (fst j))
    (v : S₊∙ 11 →∙ S₊∙ 6)
    (mark : ∣ j ∘∙ v ∣₂ ≡ ∣ HopfInvariantOne.Geometry.FiberSquareNaturality.boundary h ∘∙ e ∣₂)
    (k : L.James) (reflects : Reflects k) where
    open J.At h 10
    Miss = (x : fst A.A) → pos 2 ℤ[ A.A ]· x ≡ 1π' _ → fst F x ≡ ∣ η 10 ∣₂ → ⊥
    Read = (g : P.M →∙ S₊∙ 10) → Test.Twice k g → ∣ k ∘∙ Test.b k g v ∣₂ ≡ ∣ const∙ _ _ ∣₂

    private
      module With (g : P.M →∙ S₊∙ 10) (p : ∣ g ∘∙ P.bottom ∣₂ ≡ ∣ η 7 ∣₂) where
        open D.Over h j e v mark (unit ∘∙ g) using (r; b; solution)
        module Low = D.Over h j e v mark ((unit ∘∙ g) ∘∙ P.bottom)
        abstract
          value : B.high ∣ Low.r ∣₂ ≡ ∣ η 10 ∣₂
          value = cong B.high (cong ∣_∣₂ (loop-ext (λ _ → refl))
            ∙ cong (ST.map (triple ∘∙_)) p) ∙ J.evaluate 10 (η 7)
            ∙ cong ∣_∣₂ triple-η

          low : isInIm F ∣ η 10 ∣₂ → ∣ b ∘∙ P.bottom ∣₂ ≡ 1π' 11
          low hit = cong ∣_∣₂ (∘∙-assoc (Ω→ v) (unit ∘∙ g) P.bottom)
            ∙ post-injective 10 (Ω→ j) (isConnectedΩ→ 13 j (isConnectedFunSubtr 14 3 _ cj))
              ∣ Low.b ∣₂ (Low.obstruction (T.rec T.squash₁ (λ { (x , q) →
                repr (A.low x) (isoFunInjective B.a _ _ (sym (compare (A.low x))
                  ∙ cong (fst F) (Iso.sec A.a x) ∙ q ∙ sym value)) }) hit))
            where
            repr : (x : fst A.R) → fst L x ≡ ∣ Low.r ∣₂ → Low.Lifts
            repr = ST.elim (λ _ → isProp→isSet λ _ _ → funExt (λ _ → T.squash₁ _ _))
              λ x q → T.∣ x , q ∣₁

          collapse : isInIm F ∣ η 10 ∣₂ → ∣ k ∘∙ b ∣₂ ≡ ∣ const∙ _ _ ∣₂ → ∣ b ∣₂ ≡ ∣ const∙ _ _ ∣₂
          collapse hit t = T.rec (ST.squash₂ _ _) (λ { (y , q) → sym q
            ∙ U.killed ∣ y ∣₂ (reflects y (V.divisible ∣ k ∘∙ y ∣₂
              (cong ∣_∣₂ (∘∙-assoc k y P.top) ∙ cong (ST.map (k ∘∙_)) q ∙ t))) })
            (Exactness.Factor.through-top P.degree b (low hit))

          contradiction : Miss → ∣ b ∣₂ ≡ ∣ const∙ _ _ ∣₂ → ⊥
          contradiction miss z = T.rec isProp⊥ (λ { (x , t) → miss (A.high (X.image ∣ x ∣₂))
            (A.doubles _ (X.obstruction _ T.∣ ∣ x ∣₂ , refl ∣₁))
            (compare (X.image ∣ x ∣₂) ∙ cong B.high (cong ∣_∣₂ (sym (∘∙-assoc f x P.bottom))
              ∙ cong (ST.map (_∘∙ P.bottom)) t ∙ cong ∣_∣₂ (∘∙-assoc (Ω→ e) (unit ∘∙ g) P.bottom))
            ∙ value) }) (solution (cong (ST.map (Ω→ j ∘∙_)) z ∙ cong ∣_∣₂ (loop-ext (λ _ → snd (Ω→ j)))))

    abstract
      obstruction : isInIm F ∣ η 10 ∣₂ → Miss → Read → P.Null → ⊥
      obstruction hit miss read n = T.rec isProp⊥ (λ { (g , p) → With.contradiction g p miss
        (With.collapse g p hit (read g (MooreUnitAction.null n (unit ∘∙ g)))) }) extend

      shift : isInIm F ∣ η 10 ∣₂ → Miss → Read → P.Shift
      shift hit miss read = T.rec (ST.squash₂ _ _)
        (Sum.rec (λ n → Cubical.Data.Empty.rec (obstruction hit miss read n)) (λ x → x)) P.alternatives

open import Cubical.Foundations.Equiv using (fiber; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero≠fone)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
import Cubical.Algebra.Group.Instances.IntMod
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.ClassicalLow using (first; first-at-one)
open import StableSecond using (second-stem)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (nine-five; twelve-five; thirteen-six; fourteen-seven)
open import SevenLiftClass using (σ′)
open import SevenRestriction using (encode; u; one; letter)
open import SevenFibreHopf using (H)
open import SixFibreDetection using (detect)
open import FibreCohomology using (down)
import SixJames
import SixHopfParity
import TenthDescent
import JamesCupLift
import SixthFibre
import SevenLift
import SevenColumns
import SixBoundaryBasis as B
module W = MooreUnitWitness
import MooreUnitPair as P
open IsGroupHom
open ST using (∣_∣₂)

private module Cup = JamesCupLift.At 4

module Entry (h : Cup.James) (p : Cup.Agreement encode u h) where
  open SixthFibre.On h p using (module D; module F; connected)
  abstract
    cj : isConnectedFun 17 (fst D.j)
    cj y = Tr.rec isPropIsContr (λ q → subst (λ z → isConnected 17 (fiber (fst D.j) z)) q connected)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 5 D.first) (pt F.fib) y))
  module Basis = B.Over h D.j D.first cj

private
  module Six (k : SixJames.James) (q : SixJames.Agreement k) where
    module J = SixHopfParity.At k q
    module E = TenthDescent.Edge {X = S₊∙ 5} k J.D.j (λ _ → refl) 10
    R = π'Gr 12 (S₊∙ 6)
    S = π'Gr 11 (Ω (S₊∙ 6))
    U = π'Gr 11 (Ω (S₊∙ 11))
    V = Stem.G 2 7
    a = L.Source.up 11
    b = L.Source.down 11
    f = L.Target.up 11
    g = L.Target.down 11
    e = suspMapπ'Hom {A = S₊∙ 5} 11

    abstract
      gap : isContr (π' 11 J.G.fib)
      gap = detect 10 J.G.fib (isConnectedSubtr 3 6 J.D.second)
        (λ Z → down Z 11 (down Z 12 (down Z 13 (J.D.acyclic J.C.comparison Z))))

      two : (x : fst U) → pos 2 ℤ[ U ]· x ≡ 1π' 12
      two x = sym (Iso.ret (fst (L.Target.adj 11)) _)
        ∙ cong (fst g) (homPresℤ· f x (pos 2) ∙ Chart.period 1 V (second-stem 7) _)
        ∙ pres1 (snd g)

      reflects : W.Reflects k
      reflects y even = T.rec T.squash₁ (λ { (v , t) → T.map (λ { (x , r) → div ∣ y ∣₂ x r })
        (E.factor gap ∣ y ∣₂ (sym t ∙ two v)) }) even
        where
        div : (w : fst S) (x : fst (π'Gr 11 (S₊∙ 5))) → fst e x ≡ fst a w →
          Σ[ z ∈ fst S ] pos 2 ℤ[ S ]· z ≡ w
        div w x r = let z , l = Chart.divide 59 R thirteen-six 29 2 refl (fst a w)
                          (cong (pos 30 ℤ[ R ]·_) (sym r) ∙ sym (homPresℤ· e x (pos 30))
                            ∙ cong (fst e) (Chart.period 29 _ twelve-five x) ∙ pres1 (snd e)) in
          fst b z , sym (homPresℤ· b z (pos 2)) ∙ cong (fst b) l ∙ Iso.ret (fst (L.Source.adj 11)) w

      transfer : (v : S₊∙ 11 →∙ S₊∙ 6) (t : P.M →∙ S₊∙ 10) → Test.Twice k t →
        ∣ k ∘∙ Test.b k t v ∣₂ ≡ ∣ const∙ _ _ ∣₂
      transfer v t p = sym (Test.at-v k t v) ∙ J.Test.transfer J.detects (Chart.period 1 _ nine-five _)
        (Test.read k t) (Test.twice-unit k t ∙ p) _ (J.Low.following ∣ v ∣₂)

  module Apply (h : Cup.James) (p : Cup.Agreement encode u h)
    (k : SixJames.James) (q : SixJames.Agreement k)
    (v : S₊∙ 11 →∙ S₊∙ 6) (mark : Entry.Basis.Mark h p v) where
    open Entry h p
    module A = W.Over h (SixthFibre.On.D.j h p) cj v mark k (Six.reflects k q)
    U = π'Gr 13 (S₊∙ 7)
    G = Stem.G 1 10

    abstract
      miss : A.Miss
      miss x t r = fzero≠fone {k = 0} (sym (retEq s (0 , tt)) ∙ cong (invEq s)
        (pres1 (snd (first 10)) ∙ sym (Chart.period 1 G (first 10) (fst (H h 12) y))
          ∙ sym (homPresℤ· (H h 12) y (pos 2)) ∙ cong (fst (H h 12)) l
          ∙ r ∙ sym (first-at-one 10)) ∙ retEq s (1 , tt))
        where
        s : fst (Cubical.Algebra.Group.Instances.IntMod.ℤGroup/ 2) Cubical.Foundations.Equiv.≃ fst G
        s = fst (first 10)
        pair : Σ[ y ∈ fst U ] pos 2 ℤ[ U ]· y ≡ x
        pair = Chart.divide 119 U fourteen-seven 59 2 refl x
          (multiply U x 30 2 ∙ cong (pos 30 ℤ[ U ]·_) t ∙ rUnitℤ· U (pos 30))
        y : fst U
        y = fst pair
        l : pos 2 ℤ[ U ]· y ≡ x
        l = snd pair
      shift : P.Shift
      shift = A.shift T.∣ σ′ , SevenLift.On.lower-value h (fst p)
        (SevenColumns.On.embedding h (SixthFibre.On.pulls h p)) ∣₁ miss (Six.transfer k q v)

abstract
  shift : P.Shift
  shift = T.rec (ST.squash₂ _ _) (λ { (h , p) → T.rec (ST.squash₂ _ _) (λ { (k , q) →
    T.rec (ST.squash₂ _ _) (λ { (v , t) → Apply.shift h p k q v t }) (Entry.Basis.choose h p)
    }) SixJames.extension }) (Cup.extension encode one u letter)
