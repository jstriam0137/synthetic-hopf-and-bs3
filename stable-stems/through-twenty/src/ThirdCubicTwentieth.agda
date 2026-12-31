{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThirdCubicTwentieth where

-- The cubic James invariant of π₂₁(S³) has image annihilated by 64.
-- The same model will control the double suspension of its kernel.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import ThreeByThree using (send; Period; Reflects)

private module ThirdCubicNineteen where
  -- The boundary π₂₁(S⁷) → π₁₉(fib H₃) detects all ternary classes.
  -- Indeed the bottom image of ζ₅α₁(16) survives in the fibre, but its
  -- projection is killed by the suspension injection on S³.

  open import Cubical.Relation.Nullary using (¬_)

  private module TernaryBoundaryLine where
    -- A nonzero ternary class in the kernel of a projection identifies
    -- a boundary injective on its ternary line.
    open import Cubical.Data.Nat using (ℕ; _·_)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import ChosenCharts using (C)
    open import RelativeMultiple using (Killed)
    import TernaryLine

    module Along {B F A : Group₀} (cb : Comm B)
        (d : GroupHom B F) (p : GroupHom F A)
        (exact : (x : fst F) → isInKer p x → isInIm d x)
        (m : ℕ) (u : Inverse 3 m) (bound : Killed (3 · m) B)
        (chart : GroupEquiv (C 3) (Torsion.group B cb 3)) (w : fst F)
        (t : Period 3 F w) (live : ¬ (w ≡ GroupStr.1g (snd F))) (z : isInKer p w) where
      private
        module B = GroupStr (snd B)
        module F = GroupStr (snd F)
        module D = TernaryLine.At.Read _ cb d chart

      abstract
        detects : Reflects 3 d
        detects x a b = T.rec (B.is-set _ _) (λ { (v , e) →
          D.reflects (pos m ℤ[ B ]· v) (sym (multiply B v 3 m) ∙ bound v)
            (λ q → live (sym (snd u F w t)
              ∙ cong (pos (fst u) ℤ[ F ]·_)
                (cong (pos m ℤ[ F ]·_) (sym e) ∙ sym (homPresℤ· d v (pos m)) ∙ q)
              ∙ rUnitℤ· F _)) x a b }) (exact w z)

  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π'; π'-comm)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemSeven.FourthStem using () renaming (q to hopf; chart to bundle)
  open import SuspensionComposition using (iterate; module Post)
  open import PrimaryCompare using (reduce)
  open import PrimitiveDegree using (Primitive)
  open import ThirdCubicInvariant using (James)
  open import ThirdCubicBridge using (Bridge; Extended; Higher)
  open import ThirdCubicLifting using (module L; module A; module B)
  open import SevenThirdChart using (module T₇)
  open import ElevenThreePrimary using (Root)
  open import FourteenFifthComplete using (module Mark; double-five)
  open import FourteenFifthBounds using (five; nine)
  import StemSeven.JamesCoordinates as Coordinates
  import SevenThirdChart
  import SevenTernaryMark
  import AdjoinedSphereAction
  import PrimitiveSphereLift

  open IsGroupHom

  W = π'Gr 18 (S₊∙ 5)
  R = π'Gr 4 (Ω (S₊∙ 3))
  U = π'Gr 20 (S₊∙ 7)
  G = π'Gr 19 (S₊∙ 3)
  V = π'Gr 18 (Ω (S₊∙ 3))
  cu = π'-comm 19 {A = S₊∙ 7}
  module Seven = SevenThirdChart.At nine

  private
    module J = Coordinates.On hopf bundle 19
    module With (g : S₊∙ 5 →∙ Ω (S₊∙ 3)) where
      module M = AdjoinedSphereAction.At 4 1 g
      module P = Post 19 5 2 M.v

      abstract
        dies : (x : fst W) → Period 3 W x → isInKer (π'∘∙Hom 18 g) x
        dies x p = sym (Iso.ret (fst (A.adj 18)) _) ∙ cong (fst (A.down 18))
          (J.injective _ (cong (fst J.∂)
            (cong (fst J.E) (M.On.formula 18 x) ∙ P.natural 1 (fst (M.On.E 18) x)
              ∙ cong (fst (π'∘∙Hom 20 (SuspensionComposition.raise 5 2 1 M.v))) (double-five x p)
              ∙ pres1 (snd (π'∘∙Hom 20 (SuspensionComposition.raise 5 2 1 M.v)))) ∙ pres1 (snd J.∂)))
            ∙ pres1 (snd (A.down 18))

  module At (h : James) (e : Higher h) where
    open Bridge (Extended.basic (Higher.extended e))
    H = π'Gr 18 F.fib
    p = F.fib→A 18
    δ = compGroupHom (B.down 19) (F.B→fib 18)
    b = compGroupHom (π'∘∙Hom 4 k) (F.fib→A 4)
    low = reduce {W} 3 2 (inverse 3 2 2 1 refl) five

    private
      abstract
        exact : (x : fst H) → isInKer p x → isInIm δ x
        exact x z = T.map (λ { (v , t) → fst (B.up 19) v ,
          cong (fst (F.B→fib 18)) (Iso.ret (fst (B.adj 19)) v) ∙ t })
          (F.Ker-fib→A⊂Im-B→fib 18 x z)

    module Given (g : S₊∙ 5 →∙ Ω (S₊∙ 3)) (prim : Primitive R ∣ g ∣₂)
        (u : S₊∙ 5 →∙ X) (same : fst b ∣ u ∣₂ ≡ ∣ g ∣₂) (r : Root) where
      module N = PrimitiveSphereLift.At.In q k (fst , refl) (to-sphere 1) g prim u same 15
      open Mark r using (value; period; nonzero)
      x = fst N.lift₀ value

      private
        abstract
          live : ¬ (x ≡ 1π' 19)
          live v = nonzero (N.reflects (Higher.to-fibre₁₉ e) low value period v)

          zero : isInKer p x
          zero = N.agrees value ∙ With.dies g value period

        module D = TernaryBoundaryLine.Along cu δ p exact 64 (inverse 3 64 1 21 refl)
          Seven.exponent SevenTernaryMark.chart x (send {n = 3} N.lift₀ value period) live zero

      abstract
        detect : Reflects 3 δ
        detect = D.detects

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import RelativeMultiple using (Killed)
open import ThirdCubicInvariant using (James; Agreement)
open import ThirdCubicBridge using (Bridge; Extended; Higher; Model; module ModelAt)
open import ThirdCubicLifting using (module L; module A; module B)
open ThirdCubicNineteen using (module At; U; module Seven)
open import PrimitiveDegree using (Primitive)
open import ElevenThreePrimary using (roots)
import ThirdCubicDescent
import ThirdCubicImage
import PrimeCofibreTransfer
import FifteenFifthExponent
import FiveDouble
open IsGroupHom

bound : Killed 30 (π'Gr 19 (S₊∙ 5))
bound = FifteenFifthExponent.At.exponent FiveDouble.division

module On (m : Model) where
  private module M = ModelAt m
  abstract
    reflect : Reflects 3 (π'∘∙Hom 18 M.q)
    reflect = PrimeCofibreTransfer.On.Back.reflect 3 15 M.q
      (isConnectedSubtr 3 3 (sphereConnected 5)) M.connected-q M.compare 10 (inverse 3 10 1 3 refl) bound

G = π'Gr 20 (S₊∙ 3)
module Given (h : James) (a : Agreement h) where
  Kills = (x : fst G) → Period 64 U (fst (L.H h 19) x)
  private
    module Basis = ThirdCubicDescent.Given ThirdCubicImage.charts

    abstract
      prop : isProp Kills
      prop = isPropΠ λ _ → S.squash₂ _ _

    module Over (e : Higher h) where
      open Bridge (Extended.basic (Higher.extended e))
      module J = At h e
      abstract
        from : (g : S₊∙ 5 →∙ ThirdCubicDescent.Y) → Primitive ThirdCubicDescent.R ∣ g ∣₂ →
          (u : S₊∙ 5 →∙ X) → fst J.b ∣ u ∣₂ ≡ ∣ g ∣₂ → Kills
        from g prime u eq = T.rec prop (λ r x → J.Given.detect g prime u eq r _ (Seven.period _)
            (homPresℤ· J.δ (fst (L.H h 19) x) (pos 64)
              ∙ cong (pos 64 ℤ[ J.H ]·_) (F.Im-A→B⊂Ker-B→fib 18 _ T.∣ fst (A.down 19) x ,
                sym (Iso.ret (fst (B.adj 19)) _) ∣₁)
              ∙ rUnitℤ· J.H (pos 64))) roots

        inner : (g : S₊∙ 5 →∙ ThirdCubicDescent.Y) → Primitive ThirdCubicDescent.R ∣ g ∣₂ → Kills
        inner g prime = T.rec prop (λ { (v , t) → choose v t }) (onto ∣ g ∣₂)
          where
          choose : (v : π' 5 X) → fst J.b v ≡ ∣ g ∣₂ → Kills
          choose = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → prop)) (from g prime)

        result : Kills
        result = S.elim {B = λ x → Primitive ThirdCubicDescent.R x → Kills}
          (λ _ → isProp→isSet (isPropΠ λ _ → prop)) inner Basis.α Basis.indivisible

  abstract
    kills : Kills
    kills = T.rec prop Over.result (ThirdCubicBridge.through-nineteen h a)
