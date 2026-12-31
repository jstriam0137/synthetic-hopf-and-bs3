{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenSevenExponent where

-- The two-divisible image of doubling vanishes by finite
-- generation and the absence of odd torsion.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T

private module SixteenSevenHalves where
  -- The two James fibres suffice to halve every double on S⁷.

  private module ProjectedHalves where
    -- Lifting a half through a connecting map. Only the projected
    -- lower image needs to have exponent two. The following group
    -- can have arbitrary odd torsion provided its binary torsion is bounded.
    open import Cubical.Data.Nat using (ℕ; suc; zero; _·_; _^_)
    import Cubical.Data.Sum.Base as Sum
    open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.TorsionTransfer using (Comm; module Torsion)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import ThreeByThree using (send; Period)
    open import PrimeTransfer using (Reduced)
    open IsGroupHom

    import EvenResidual

    module Along (X : Group₀) (c : Comm X) (G : Group₀) (s : Comm G) (f : GroupHom X G) where
      module A = GroupStr (snd X)
      module B = GroupStr (snd G)
      module F = EvenResidual.At G s
      two = Torsion.scale X c 2
      Fits : fst X → Type₀
      Fits x = F.Fits (fst f x)

      private
        abstract
          double : (x : fst X) → Fits (fst two x)
          double x = subst F.Fits (sym (homPresℤ· f x (pos 2))) (F.double (fst f x))

          undo : (x y : fst X) → Fits y → Fits (x A.· A.inv y) → Fits x
          undo x y h p = F.undo (fst f x) (fst f y) h (subst F.Fits
            (pres· (snd f) x (A.inv y) ∙ cong (fst f x B.·_) (presinv (snd f) y)) p)

      module Exact {B D Y : Group₀}
        (i : GroupHom B X) (d : GroupHom X D) (j : GroupHom D Y)
        (prev : (x : fst X) → isInKer d x → isInIm i x)
        (next : (x : fst D) → isInKer j x → isInIm d x)
        (last : (x : fst D) → isInIm d x → isInKer j x)
        (fits : (x : fst B) → Period 2 G (fst f (fst i x)))
        (halve : (x : fst D) → T.∥ Σ[ y ∈ fst D ] pos 2 ℤ[ D ]· y ≡ x ∥₁)
        (small : Reduced 8 Y) where
        private
          module Z = GroupStr (snd D)
          abstract
            divide : (k : ℕ) (x : fst D) →
              T.∥ Σ[ y ∈ fst D ] pos (2 ^ k) ℤ[ D ]· y ≡ x ∥₁
            divide zero x = T.∣ x , Z.·IdR x ∣₁
            divide (suc k) x = T.rec T.squash₁ (λ { (y , p) → T.map
              (λ { (z , t) → z , multiply D z 2 (2 ^ k)
                ∙ cong (pos 2 ℤ[ D ]·_) t ∙ p }) (divide k y) }) (halve x)

            right : (x : fst X) (z : fst D) → pos 64 ℤ[ D ]· z ≡ fst d x →
              isInIm d (pos 8 ℤ[ D ]· z)
            right x z p = next _ (homPresℤ· j z (pos 8) ∙ small _
              (sym (multiply Y (fst j z) 8 8)
              ∙ sym (homPresℤ· j z (pos 64)) ∙ cong (fst j) p ∙ last _ T.∣ x , refl ∣₁))

            adjust : (x z : fst X) → fst d z ≡ fst d x → Fits z → Fits x
            adjust x z e t = undo x z t (T.rec T.squash₁
              (λ { (u , r) → subst Fits r (F.involution _ (fits u)) })
              (prev (x A.· A.inv z) (pres· (snd d) x (A.inv z)
                ∙ cong (fst d x Z.·_) (presinv (snd d) z ∙ cong Z.inv e) ∙ Z.·InvR _)))

        abstract
          all : (x : fst X) → Fits x
          all x = T.rec T.squash₁ (λ { (z , e) → T.rec T.squash₁
            (λ { (u , t) → adjust x (fst two (pos 4 ℤ[ X ]· u))
              (homPresℤ· d _ (pos 2) ∙ cong (pos 2 ℤ[ D ]·_) (homPresℤ· d u (pos 4))
                ∙ sym (multiply D (fst d u) 2 4) ∙ cong (pos 8 ℤ[ D ]·_) t
                ∙ sym (multiply D z 8 8) ∙ e)
              (double _) }) (right x z e) }) (divide 6 (fst d x))

  private module SixteenSixPeriod where
    -- Every class from S⁶ has order dividing two after one suspension.

    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.SetTruncation as S
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import ThreeByThree using (Period)

    private module SixteenZetaOrder where
      -- The Toda lift of a primitive binary generator has a suspension
      -- killed by two, since it is a composite with a ninth-stem class.
      open import Cubical.HITs.Susp using (suspFun∙)
      open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; π'∘∙Hom; 1π')
      open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
      open import Cubical.Algebra.Group.Base using (GroupStr)
      open import Cubical.Algebra.Group.Properties using (module GroupTheory)
      open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
      open import LowProducts using (η)
      open import SuspendedClasses using (normalize)
      open import SixteenSixExact using (A₆; Y; H)
      open import SixteenSixDouble using (E₆)
      open import SixteenSixExponent using (A₇)
      open import Cubical.Foundations.Equiv using (invEq; secEq)
      open import Cubical.Data.Sigma using (≡-×)
      open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom)
      open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
      open import StableStems.Range using (module Stem)
      open import StemSeven.TorsionTransfer using (module Torsion)
      open import ThreeByThree using (send)
      import NineClassification as N₉
      open import ZetaBracketParity using (c)
      import SixteenSixDouble as D
      import SixteenZetaLift as Z
      import HigherStems.Toda as Toda
      import TodaSuspension
      import TodaNullFactor
      import SixJames
      open IsGroupHom
      open S using (∣_∣₂)

      double = Torsion.scale A₇ (π'-comm 21 {A = S₊∙ 7}) 2
      P = compGroupHom E₆ double
      private
        module A = GroupStr (snd A₇)
        F₂ = ℤGroup/ 2
        bit : (x : fst F₂) → Period 2 F₂ x
        bit = ℤ/2-elim {A = Period 2 F₂} refl refl
        abstract
          nine : (x : fst (Stem.G 9 3)) → Period 2 (Stem.G 9 3) x
          nine x = T.rec (S.squash₂ _ _) (λ c →
            let v = invEq (fst c) x in
            cong (pos 2 ℤ[ Stem.G 9 3 ]·_) (sym (secEq (fst c) x))
            ∙ send {n = 2} (GroupEquiv→GroupHom c) v
              (≡-× (bit (fst v)) (≡-× (bit (fst (snd v))) (bit (snd (snd v)))))) (N₉.classified 3)

          killed : (k : S₊∙ 14 →∙ S₊∙ 7) (g : S₊∙ 23 →∙ S₊∙ 14) →
            Period 2 A₇ ∣ k ∘∙ g ∣₂
          killed k g = send {n = 2} (π'∘∙Hom 22 k) ∣ g ∣₂ (nine ∣ g ∣₂)
        t = suspMap 20 c
        module N = TodaNullFactor.At {E = S₊∙ 7} (η 9) t
        module K (w : S₊∙ 11 →∙ S₊∙ 6) where
          module V = TodaSuspension.Between w (η 8) c
          abstract
            vanishes : (x : fst A₆) → Toda.Bracket.Member w (η 8) c x → isInKer P x
            vanishes x m = sym (GroupTheory.invInv A₇ (fst P x))
              ∙ cong A.inv (sym (presinv (snd double) (fst E₆ x)) ∙ zero)
              ∙ GroupTheory.inv1g A₇
              where
              zero : isInKer double (A.inv (fst E₆ x))
              zero = T.rec (A.is-set _ _) (λ { (k , p) → cong (fst double) (sym p)
                ∙ killed k (suspFun∙ (fst t)) }) (N.factor _
                  (V.member-at (const∙ _ _) (η 9) t
                    (cong ∣_∣₂ (normalize 10 w) ∙ D.Section.zero w)
                    (cong ∣_∣₂ (normalize 11 (η 8))) (cong ∣_∣₂ (normalize 20 c)) x m))

      module On (h : SixJames.James) (p : SixJames.Agreement h) where
        abstract
          exists : T.∥ Σ[ x ∈ fst A₆ ] isInKer P x × (¬ Period 252 Y (fst (H h) x)) ∥₁
          exists = T.rec T.squash₁ (λ { (w , q) → T.map
            (λ { (x , m , d) → x , K.vanishes w x m , d }) (Z.With.lift-odd h w q) }) (D.On.exists h p)

    open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupEquiv)
    open import SixHopfParity using (I₁₁; id₁₁; module L)
    open import ChosenCharts using (C)
    open import SixteenSixExact using (A₅; A₆; Y; E₅; H; module On)
    open import SixteenSixExponent using (Previous; c; exponent)
    open import SixteenSixExponent using (A₇; Up)
    open SixteenZetaOrder using (P; double)
    open import ThreeByThree using (send)
    open import ElevenStability using (eleven)
    import SixteenSixDouble as D
    module Z = SixteenZetaOrder
    import ElevenComplete
    import CyclicKernelSection
    import ExactSectionImage
    import SixJames
    open IsGroupHom
    open S using (∣_∣₂)

    Both = compGroupHom E₅ P
    Section : SixJames.James → Type₀
    Section h = T.∥ Σ[ s ∈ GroupHom Y A₆ ] ((y : fst Y) → fst (H h) (fst s y) ≡ y)
      × ((y : fst Y) → isInKer P (fst s y)) ∥₁

    module At (exp : Previous) (h : SixJames.James) (p : SixJames.Agreement h) where
      private
        module With (w : S₊∙ 11 →∙ S₊∙ 6) (q : fst (L.H h 9) ∣ w ∣₂ ≡ pos 2 ℤ[ I₁₁ ]· id₁₁) where
          module U = D.On.With h p w q
          abstract
            dead : (y : fst Y) → isInKer P (fst U.s y)
            dead y = cong (fst double) (U.killed y) ∙ pres1 (snd double)

          module Given (e : GroupEquiv (C 504) Y) (x : fst A₆)
            (k : isInKer P x) (t : ¬ Period 252 Y (fst (H h) x)) where
            module M = CyclicKernelSection.At (π'-comm 20 {A = S₊∙ 11}) 251 e (H h) P U.s U.full dead
            module V = M.With x k t (exponent exp)
            build : Section h
            build = T.∣ V.section , V.lifts , V.dies ∣₁

          abstract
            get : Section h
            get = T.rec2 T.squash₁ (λ e x → Given.build e (fst x) (fst (snd x)) (snd (snd x)))
              (ElevenComplete.Along.cyclic (invGroupEquiv eleven)) (Z.On.exists h p)

      abstract
        section : Section h
        section = T.rec T.squash₁ (λ q → With.get (fst q) (snd q)) (D.On.exists h p)

      module Split (s : GroupHom Y A₆) (r : (y : fst Y) → fst (H h) (fst s y) ≡ y)
        (d : (y : fst Y) → isInKer P (fst s y)) =
        ExactSectionImage.At c E₅ (H h) (On.exact h p) (On.annihilate h p) P s r d

      abstract
        descend : (x : fst A₆) → isInIm Both (fst P x)
        descend x = T.rec T.squash₁ (λ a → Split.descend (fst a) (fst (snd a)) (snd (snd a)) x) section

    abstract
      period : Previous → (x : fst A₆) → Period 2 A₇ (fst D.E₆ x)
      period exp x = T.rec (S.squash₂ _ _) (λ a → T.rec (S.squash₂ _ _)
        (λ { (v , t) → sym t ∙ send {n = 2} Up v (exp v) })
        (At.descend exp (fst a) (snd a) x)) SixJames.extension

  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import ThreeByThree using (send; Period)
  open import PrimeTransfer using (Reduced)
  open import StemSeven.TorsionTransfer using (inverse; module Torsion)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import SevenRestriction using (encode; u; letter; one)
  open import SevenFibreHopf using (H)
  open import SixteenSevenAxis using (module Cup)
  open import SixteenSixExact using (A₆)
  open import SixteenSixExponent using (Previous; A₇)
  open import FibreCohomology using (down)
  import FifteenSixExact as Old
  import FifteenSixOdd as Earlier

  import SixteenSevenAxis as Axis
  import SixBinaryHalves

  import ProjectedInvolution
  import EvenResidual
  import NineJamesDetection as Detection
  import TenthComplete as Ten
  import LoopHopf
  open IsGroupHom

  c = π'-comm 21 {A = S₊∙ 7}
  module X = EvenResidual.At A₇ c
  Prior = (x : fst Old.A₅) → Period 30 Old.A₅ x
  private
    module L = LoopHopf.Between (S₊∙ 6) (S₊∙ 12)
    module B = Torsion Old.A₆ Earlier.c 8

    abstract
      small : Prior → Reduced 8 Old.A₆
      small exp x t = sym (snd (inverse 8 15 7 13 refl) Old.A₆ (fst B.scale x) t)
        ∙ cong (pos 7 ℤ[ Old.A₆ ]·_) (sym (homPresℤ· B.scale x (pos 15))
          ∙ sym (multiply Old.A₆ x 8 15) ∙ multiply Old.A₆ x 2 60
          ∙ cong (pos 2 ℤ[ Old.A₆ ]·_) (Earlier.upper exp x) ∙ rUnitℤ· Old.A₆ (pos 2))
        ∙ rUnitℤ· Old.A₆ (pos 7)

  module At (exp : Previous) (earlier : Prior) (h : Cup.James) (p : Cup.Agreement encode u h) where
    private
      module J = SixBinaryHalves.On h p
      module D = J.G
      module V = L.With h J.D.j (λ _ → refl) 21
      module N = Detection.For D.fib (isConnectedSubtr 4 13 J.I₀.connected)
      module U = L.Source 21
      module R = L.Target 21
      module F = J.I₀.F
      W = π'Gr 21 F.fib
      out = compGroupHom V.project U.up
      module Q = ProjectedHalves.Along W (π'-comm 20 {A = F.fib}) A₇ c out

      abstract
        images : (x : fst A₆) → Period 2 A₇ (fst out (fst J.include x))
        images x = cong (pos 2 ℤ[ A₇ ]·_) (sym (V.square x)) ∙ SixteenSixPeriod.period exp x

      module K = Q.Exact J.include (D.B→fib 20) (D.fib→A 20)
        (D.Ker-B→fib⊂Im-A→B 20) (D.Ker-fib→A⊂Im-B→fib 20) (D.Im-B→fib⊂Ker-fib→A 20)
        images (N.halves 18 (λ Z a → down Z 21 (J.high Z a))) (small earlier)

      abstract
        ker : (x : fst A₇) → isInKer (H h 21) x → X.Fits x
        ker x t = T.rec T.squash₁ (λ { (v , e) → subst X.Fits
          (cong (fst U.up) e ∙ Iso.sec V.adj x) (K.all v) })
          (F.Ker-A→B⊂Im-fib→A 21 (fst U.down x)
            (isoFunInjective (fst R.adj) _ _ (t ∙ sym (pres1 (snd R.up)))))

    abstract
      all : (x : fst A₇) → X.Fits x
      all x = T.rec T.squash₁ (λ a → ProjectedInvolution.At.full c (H h 21) (Ten.stable 1)
        (fst a) (fst (snd a)) (fst (snd (snd a))) ker x) (Axis.At.witness h p)

  abstract
    fits : Previous → Prior → (x : fst A₇) → X.Fits x
    fits exp k x = T.rec T.squash₁ (λ a → At.all exp k (fst a) (snd a) x) (Cup.extension encode one u letter)

open import Cubical.Data.Nat using (ℕ; suc; _·_)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ThreeByThree using (Period)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SixteenSevenGenerated using (V; generated; Previous₁₄; Previous₁₅)
open SixteenSevenHalves using (module X; fits; Prior)
open import SixteenSixExponent using (A₇; Previous)
import DyadicSplitting
import OddComplement

Odd = (r : ℕ) (x : fst A₇) → Period (suc (2 · r)) A₇ x → x ≡ 1π' 23
Bound = (x : fst A₇) → Period 2 A₇ x
module At (exp : Previous) (earlier : Prior) where
  private module O = DyadicSplitting.For V 1
  abstract
    halves : O.Halves
    halves x = T.map (λ { (v , t) → v ,
      cong₂ X.A._·_ (cong (v X.A.·_) (sym (X.A.·IdR v))) (cong (v X.A.·_) (sym (X.A.·IdR v)))
      ∙ cong (pos 2 ℤ[ A₇ ]· v X.A.·_) (sym (X.A.·IdR _))
      ∙ sym (multiply A₇ v 2 2) ∙ t ∙ cong (x X.A.·_) (X.A.·IdR x) }) (fits exp earlier x)

  module With (a : Previous₁₄) (b : Previous₁₅) (odd : Odd) where
    private module M = OddComplement.For.Bound V 1 (generated a b) halves
    abstract
      exponent : Bound
      exponent x = cong (x X.A.·_) (X.A.·IdR x)
        ∙ T.rec (S.squash₂ _ _) (λ { (k , p) → odd k _ (p x) }) M.exponent
