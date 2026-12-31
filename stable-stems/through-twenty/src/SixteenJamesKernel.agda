{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenJamesKernel where

-- The two-torsion kernel of H₃ on π₁₉(S³) is a single suspension
-- class. The preceding boundary kills both generators in degree twenty.

import Cubical.HITs.PropositionalTruncation as T

private module FifteenJamesSurjective where
  -- The two axes on S⁵ lift through H₃ in degree twenty. On the first
  -- axis this uses the James two-cell model, on the second it uses
  -- postcomposition naturality of the bracket producing ρⁱᵛ.

  private module JamesBracketLift where
    -- μ₃ has Hopf image σ‴ and order two. Moving the first entry
    -- of the fifth-sphere bracket through the James map therefore
    -- lifts a marked representative of ρⁱᵛ.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.SetTruncation as S
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
    open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ⁻)
    open import Cubical.Algebra.Group.Morphisms using (isInIm)
    open import HigherStems.ScalarComposition using (degree; source-degree)
    open import ThreeByThree using (send)
    open import UnstableClient using (twelve-five)
    open import ThirdJamesMark using (module L)
    open import JamesTest using (James; Agreement)
    open import MuClassification using (Candidate; module Candidate; james-value; exists)
    open import FifteenFifthBracket using (Witness; lifted)
    import CyclicInvolutionMatch
    import HigherStems.Toda as Toda
    import HigherStems.TodaNaturality as Natural
    import NinthStemCandidate as N
    import FifthBracketInput
    import FifthInvolution as V
    import NineGeometric as Geo
    open S using (∣_∣₂)

    private
      U = π'Gr 10 (Ω (S₊∙ 3))
      d = degree 10 2
      abstract
        involution : Geo.target ≡ V.u
        involution = CyclicInvolutionMatch.At.unique 29 twelve-five 15 refl _ V.u
          Geo.twice V.order Geo.nonzero V.nonzero

    module At (h : James) (p : Agreement h) where
      H = L.H h 18
      Hits = T.∥ Σ[ w ∈ Witness ] isInIm H (fst w) ∥₁
      private
        module With (c : Candidate) where
          f = botᵣ⁻ {A = S₊∙ 2} 11 (Candidate.μ₃ c)
          g = h ∘∙ f
          module P = Natural.Post h f d N.right-base using (class-map; member)
          module B = Toda.Bracket f d N.right-base using (Candidate; from-null-classes)

          abstract
            image : ∣ g ∣₂ ≡ fst (L.Target.down 10) V.u
            image = sym (Iso.ret (fst (L.Target.adj 10)) ∣ g ∣₂)
              ∙ cong (fst (L.Target.down 10)) (james-value h p c ∙ involution)

            possible : T.∥ B.Candidate ∥₁
            possible = B.from-null-classes (source-degree 10 2 f ∙ send {n = 2}
              (L.Source.down 10) ∣ Candidate.μ₃ c ∣₂ (Candidate.twice c)) FifthBracketInput.right

            hit : Hits
            hit = T.map (λ { (x , m) → lifted g image (P.class-map x) (P.member x m) ,
              T.∣ fst (L.Source.up 18) x , cong (fst (L.Target.up 18))
                (cong (fst (π'∘∙Hom 18 h)) (Iso.ret (fst (L.Source.adj 18)) x)) ∣₁ }) possible

      abstract
        hit : Hits
        hit = T.rec T.squash₁ With.hit exists

  private module KleinPreimages where
    -- A homomorphism hitting two specified axes hits the whole plane.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
    open import Cubical.Data.Sigma using (≡-×)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom)
    open import StemSeven.TorsionTransfer using (Comm; module Torsion)
    open import ThreeByThree using (Period)
    open import KleinKernel using (Klein)
    open IsGroupHom

    module On {G A : Group₀} (c : Comm A) (f : GroupHom G A) where
      module P = Torsion A c 2 using (group)
      module At (e : GroupEquiv Klein P.group) where
        private
          include : GroupHom P.group A
          include = fst , makeIsGroupHom λ _ _ → refl
          t = compGroupHom (GroupEquiv→GroupHom e) include
          module B = GroupStr (snd (ℤGroup/ 2))
          module M = GroupStr (snd G)
          module N = GroupStr (snd A)
          hit : fst Klein → Type₀
          hit i = isInIm f (fst t i)
          origin : hit (fzero , fzero)
          origin = T.∣ M.1g , pres1 (snd f) ∙ sym (pres1 (snd t)) ∣₁

        module Given (left : hit (fone , fzero)) (right : hit (fzero , fone)) where
          private
            one : (i : Fin 2) → hit (i , fzero)
            one = ℤ/2-elim origin left

            two : (i : Fin 2) → hit (fzero , i)
            two = ℤ/2-elim origin right

            both : (i : fst Klein) → hit i
            both (i , j) = T.rec2 T.squash₁ (λ { (v , q) (w , r) → T.∣ v M.· w ,
              pres· (snd f) v w ∙ cong₂ N._·_ q r ∙ sym (pres· (snd t) (i , fzero) (fzero , j))
              ∙ cong (fst t) (≡-× (B.·IdR i) (B.·IdL j)) ∣₁ }) (one i) (two j)

          abstract
            all : (y : fst A) → Period 2 A y → isInIm f y
            all y q = subst (isInIm f) (cong fst (secEq (fst e) (y , q))) (both (invEq (fst e) (y , q)))

  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Data.Fin.Base using (fone)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import StemSeven.FourthStem using (q)
  open import ThreeByThree using (Period)
  open import UnstableClient using (quaternionic)
  open import ThirdJamesMark using (module L)
  open import JamesTest using (James; Agreement)
  open import FifteenCirclePrimes using (G)
  open import FifteenFifthInclusion using (A₄; A₅; E₃; a; x)
  open import FifteenFifthBracket using (Witness)
  import FifteenThirdBinary as B
  import FifteenFifthBinary as Axis
  import FiveFibre
  import FiveJames

  import JamesInvolutionRead

  open IsGroupHom

  private
    e = fst (quaternionic 17)
    post = π'∘∙Hom 18 q
    module A = GroupStr (snd A₄)
    abstract
      right : (z : fst G) → fst e (1π' 19 , z) ≡ fst E₃ z
      right z = cong (A._· fst E₃ z) (pres1 (snd post)) ∙ A.·IdL _

      mono : isMono E₃
      mono {u} {v} q = cong snd (sym (retEq e (1π' 19 , u)) ∙ cong (invEq e)
        (right u ∙ q ∙ sym (right v)) ∙ retEq e (1π' 19 , v))

      inj : isInjective E₃
      inj z t = mono (t ∙ sym (pres1 (snd E₃)))

  module On (h : James) (p : Agreement h) where
    module J = JamesBracketLift.At h p using (hit)
    H = L.H h 18
    private
      abstract
        first : isInIm H a
        first = JamesInvolutionRead.At.lift-two 16 h p inj x (snd (fst (fst B.chart) fone))

      module At (w : Witness) (t : isInIm H (fst w)) (k : FiveFibre.James) (u : FiveFibre.Agreement k) where
        module R = Axis.At.Read w k u using (chart; first; second)
        module All = KleinPreimages.On.At.Given Axis.c H R.chart
          (subst (isInIm H) (sym R.first) first) (subst (isInIm H) (sym R.second) t)

    abstract
      lift : (x : fst A₅) → Period 2 A₅ x → isInIm H x
      lift y t = T.rec2 T.squash₁ (λ a b → At.All.all (fst a) (snd a) (fst b) (snd b) y t)
        J.hit FiveJames.extension

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (inverse; module Torsion; module At)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThirdJamesMark using (module L)
open import ThreeByThree using (send; Period)
open import FifteenFifthInclusion using (A₅)
open import ThirteenLow using (module Hopf)
open import FibreCohomology using (down)
open import JamesTest using (James; Agreement)
open import SixteenMuSigma using (G)
import MultipleLift
import PrimeTransfer
import JamesConnectivity
import JamesTenthColumn
import NineJamesDetection as Detection
import LoopCancellation
import FifteenThirdExponent as Third
import FifteenThirdBinary as B
private module Hit = FifteenJamesSurjective using (module On)
import BinaryEHPKernel
import BinaryTorsionSequence
open IsGroupHom

X = π'Gr 17 (S₊∙ 2)
E = suspMapπ'Hom {A = S₊∙ 2} 17
c₂ = π'-comm 16 {A = S₊∙ 2}
c₅ = π'-comm 18 {A = S₊∙ 5}
module Bit = Torsion X c₂ 2
private
  e = Hopf.chart 15
  b = GroupEquiv→GroupHom e
  v = fst (fst B.chart) fone

a = fst b (fst v)
u = fst E a
Bound = (x : fst A₅) → Period 30 A₅ x

private
  abstract
    pa : Period 2 X a
    pa = send {n = 2} b (fst v) (snd v)

    live : ¬ (a ≡ 1π' 18)
    live p = snotz (cong fst (sym (retEq (fst B.chart) fone)
      ∙ cong (invEq (fst B.chart)) (kerGroup≡ B.Primary.scale
        (sym (retEq (fst e) (fst v)) ∙ cong (invEq (fst e)) (p ∙ sym (pres1 (snd b)))
          ∙ retEq (fst e) (1π' 18)) ∙ sym (pres1 (snd B.chart)))
      ∙ retEq (fst B.chart) fzero))

    exp : (x : fst X) → Period 30 X x
    exp x = cong (pos 30 ℤ[ X ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 30} b _ (Third.exponent (invEq (fst e) x))

    cases : (x : fst X) → Period 2 X x → (x ≡ 1π' 18) ⊎ (x ≡ a)
    cases x p = decide (invEq (fst B.chart) y) (cong fst (secEq (fst B.chart) y))
      where
      y : fst B.Primary.group
      y = fst (At.restriction c₂ B.comm (GroupEquiv→GroupHom (invGroupEquiv e)) 2) (x , p)
      decide : (i : Fin 2) → fst (fst (fst B.chart) i) ≡ fst y → (x ≡ 1π' 18) ⊎ (x ≡ a)
      decide = ℤ/2-elim {A = λ i → fst (fst (fst B.chart) i) ≡ fst y → (x ≡ 1π' 18) ⊎ (x ≡ a)}
        (λ q → Sum.inl (sym (secEq (fst e) x) ∙ cong (fst b) (sym q ∙ cong fst (pres1 (snd B.chart)))
          ∙ pres1 (snd b)))
        (λ q → Sum.inr (sym (secEq (fst e) x) ∙ cong (fst b) (sym q)))

abstract
  order : Period 2 G u
  order = send {n = 2} E a pa

module On (h : James) (p : Agreement h) (bound : Bound) where
  module J = JamesTenthColumn.On h p
  module F = J.F
  module D = J.G
  module U = L.With h J.D.X.j (λ _ → refl) 17
  private module V = L.Target 18
  H = L.H h 17
  W = π'Gr 17 F.fib
  d = compGroupHom V.down (F.B→fib 17)
  i = D.A→B 17

  private
    c = JamesConnectivity.On.connected-four h p
    module N = Detection.For D.fib c using (halves)
    module C = LoopCancellation.For D.fib c 15 (λ a t → down a 18 (J.acyclic a t)) using (cancel)
    cw = π'-comm 16 {A = F.fib}
    module Square = MultipleLift.By.Exact 2 (D.fib→A 17) i (D.B→fib 16)
      (D.Ker-A→B⊂Im-fib→A 17) (D.Im-fib→A⊂Ker-A→B 17)
      (D.Ker-B→fib⊂Im-A→B 16) (D.Im-A→B⊂Ker-B→fib 16)
      c₂ (N.halves 15 (λ a t → down a 18 (J.acyclic a t))) C.cancel using (square)
    module O = BinaryTorsionSequence.Odd 15 (inverse 2 15 1 7 refl) c₂ exp using (reduced)
    module P = PrimeTransfer.Along 2 c₂ cw i Square.square O.reduced using (reflect)
    module Bdry = BinaryTorsionSequence.Odd.Map 15 (inverse 2 15 1 7 refl) c₅ bound cw d using (correct)
    module Core = BinaryEHPKernel.At.On (S₊∙ 2) (S₊∙ 4) h J.D.X.j (λ _ → refl) 16 using (module With)
    module K = Core.With C.cancel 1 7 bound using (descend)

    abstract
      zero : (x : fst A₅) → Period 2 A₅ x → isInKer d x
      zero x q = T.rec (ST.squash₂ _ _) (λ { (v , t) →
        F.Im-A→B⊂Ker-B→fib 17 _ T.∣ fst (L.Source.down 18) v ,
          sym (Iso.ret (fst V.adj) _) ∙ cong (fst V.down) t ∣₁ })
        (Hit.On.lift h p x q)

      incoming : isInKer E a → isInIm d (fst i a)
      incoming t = T.map (λ { (v , r) → fst V.up v ,
        cong (fst (F.B→fib 17)) (Iso.ret (fst V.adj) v) ∙ r })
        (F.Ker-fib→A⊂Im-B→fib 17 (fst i a) (U.lower a
          ∙ cong (fst (L.Source.down 17)) t ∙ pres1 (snd (L.Source.down 17))))

      read : (v : fst X) → (z : fst G) → Period 4 G z → fst E v ≡ z →
        (z ≡ 1π' 19) ⊎ (z ≡ u)
      read v z q t = Sum.map (λ r → sym match ∙ cong (fst E) r ∙ pres1 (snd E))
        (λ r → sym match ∙ cong (fst E) r)
        (cases y two)
        where
        y : fst X
        y = pos 3 ℤ[ X ]· (pos 15 ℤ[ X ]· v)
        two : Period 2 X y
        two = send {n = 2} (Torsion.scale X c₂ 3) _
          (sym (multiply X v 2 15) ∙ exp v)
        match : fst E y ≡ z
        match = homPresℤ· E (pos 15 ℤ[ X ]· v) (pos 3)
          ∙ cong (pos 3 ℤ[ G ]·_) (homPresℤ· E v (pos 15) ∙ cong (pos 15 ℤ[ G ]·_) t)
          ∙ snd (inverse 4 15 3 11 refl) G z q

  abstract
    nonzero : ¬ (u ≡ 1π' 19)
    nonzero r = live (P.reflect a pa (T.rec (ST.squash₂ _ _) (λ { (v , t) → sym (cong fst t)
      ∙ zero (fst v) (snd v) }) (Bdry.correct (fst i a , send {n = 2} i a pa) (incoming r))))

    killed : isInKer H u
    killed = U.annihilate a

    inner : (z : fst G) → Period 4 G z → isInKer H z → T.∥ (z ≡ 1π' 19) ⊎ (z ≡ u) ∥₁
    inner z q t = T.map (λ { (v , r) → read v z q r })
      (K.descend 2 (inverse 15 4 4 1 refl) z t T.∣ 1π' 18 , pres1 (snd E) ∙ sym q ∣₁)
