{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenLambdaHopf where

-- An element of ⟨ν₁₃, −2σ₁₆, σ₂₃⟩ with nonzero H₁₃.
-- Its right contraction comes from W₁₅. The natural lift reads
-- ν₂₃² in the fibre, which excludes every desuspension.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as ST

private module EighteenLambdaInput where
  -- The two products one suspension below the bracket are
  -- respectively zero and the Whitehead square W₁₅.

  open import Cubical.HITs.Sn.Base using (S₊∙)

  private module NegativeDouble where
    -- A negative double can be transported through any homomorphism
    -- on homotopy groups. In particular it commutes with suspension
    -- and with right composition by a suspension.
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.Homotopy.Group.Base using (-Π; ∙Π; π'∘∙Hom; π'Gr)
    open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
    open import Cubical.Algebra.Group.Morphisms
    open import DoubledCone using (module LevelAt)
    open ST using (∣_∣₂)
    open IsGroupHom

    module At {n : ℕ} {Y : Pointed₀} (a : S₊∙ (suc (suc n)) →∙ Y) where
      G = π'Gr (suc n) Y
      module A = GroupStr (snd G)
      g = a ∘∙ (-Π (LevelAt.two n))

      abstract
        marked : ∣ g ∣₂ ≡ A.inv ∣ ∙Π a a ∣₂
        marked = presinv (snd (π'∘∙Hom (suc n) a)) ∣ LevelAt.two n ∣₂
          ∙ cong A.inv (cong ∣_∣₂ (LevelAt.double n a))

        natural : {H : Group₀} (F : GroupHom G H) →
          fst F ∣ g ∣₂ ≡ GroupStr.inv (snd H) (GroupStr._·_ (snd H) (fst F ∣ a ∣₂) (fst F ∣ a ∣₂))
        natural {H} F = cong (fst F) marked ∙ presinv (snd F) ∣ ∙Π a a ∣₂
          ∙ cong (GroupStr.inv (snd H)) (pres· (snd F) ∣ a ∣₂ ∣ a ∣₂)

  open import Cubical.HITs.Susp using (suspFun∙)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import LowProducts using (ν)
  open import JoinInterchange using (normalize-many)
  import StemSeven.EtaPre as Pre
  import NullHopf
  import MarkedNullHopf
  import SquareOrder
  import ChosenSquareTrack as Square
  import EtaStageBoundary

  open ST using (∣_∣₂)

  module L = NegativeDouble.At (σ 6)
  module R = NegativeDouble.At (σ 7)
  f = suspFun∙ (fst (ν 6))
  g = L.g
  h = σ 13

  private
    X = π'Gr 21 (S₊∙ 12)
    Y = π'Gr 28 (S₊∙ 15)
    module A = GroupStr (snd X)
    module B = GroupStr (snd Y)
    pre = Pre.With.At.by (σ 12) (S₊∙ 15)
    post = π'∘∙Hom 21 f
    w = ∣ EtaStageBoundary.w ∣₂
    abstract
      base : ∣ f ∘∙ σ 6 ∣₂ ≡ 1π' 22
      base = cong (λ z → ∣ z ∘∙ σ 6 ∣₂) (normalize-many 13 10 1 (ν 6))
        ∙ NullHopf.other-order MarkedNullHopf.full

      negative : B.inv w ≡ w
      negative = sym (GroupTheory.invUniqueR Y {w} {w} (sym (cong (w B.·_) (B.·IdR w))
        ∙ SquareOrder.OddSquare.On.twice 12 98 refl))

  abstract
    first : ∣ f ∘∙ g ∣₂ ≡ 1π' 22
    first = L.natural post ∙ cong A.inv (cong₂ A._·_ base base ∙ A.·IdR A.1g)
      ∙ GroupTheory.inv1g X

    last : ∣ g ∘∙ h ∣₂ ≡ w
    last = L.natural pre ∙ cong B.inv Square.doubled ∙ negative

    left : suspFun∙ (fst f) ≡ ν 8
    left = normalize-many 14 11 1 f ∙ cong (suspMap 14) (normalize-many 13 10 1 (ν 6))

    middle : ∣ suspFun∙ (fst g) ∣₂ ≡ ∣ R.g ∣₂
    middle = cong ∣_∣₂ (normalize-many 21 14 1 g)
      ∙ L.natural (suspMapπ'Hom {A = S₊∙ 15} 21) ∙ sym R.marked

    right : suspFun∙ (fst h) ≡ σ 14
    right = normalize-many 28 21 1 h

private module NuSquareJoinLive where
  -- The join square of ν₁₁ reads the nonzero sixth-stem class
  -- ν₂₃². Only the reversed smash coordinate is needed.
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Fin.Base using (fzero≠fone; fzero; fone)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Susp using (suspFun∙; suspFunComp; suspFun)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import LowProducts using (ν; ν·ν; module νν)
  open import SuspensionComposition using (raise)
  open import JoinInterchange using (normalize-many)
  open import MarkedSixth using (sixth-stem; sixth-stem-at-one)
  import TwelveSquareTransfer
  import WhiteheadBracketCriterion
  import JamesSuspension
  import SquareOrder
  open ST using (∣_∣₂)

  module N = WhiteheadBracketCriterion.At (ν 6)
  module D = TwelveSquareTransfer.For (ν 6)
  module R = N.J.Given D.w D.evaluate

  private
    e = sixth-stem 15
    abstract
      left : νν.left 15 ≡ D.left
      left = cong (raise 13 10 12) (refl {x = ν 6}) ∙ sym (normalize-many 13 10 12 (ν 6))

      right : νν.right 15 ≡ D.right
      right = sym (normalize-many 13 10 15 (ν 6))

      marks : fst (fst e) fone ≡ ∣ suspFun∙ (fst D.w) ∣₂
      marks = sixth-stem-at-one 15 ∙ sym (ν·ν 15) ∙ cong ∣_∣₂
        (cong₂ _∘∙_ left right ∙ sym (ΣPathP
          (suspFunComp (fst (D.H.rise 10)) (fst (D.H.rise 13)) , rUnit refl)))

      detect : ¬ (∣ suspFun∙ (fst D.w) ∣₂ ≡ 1π' 29)
      detect h = fzero≠fone {k = 0} (sym (retEq (fst e) fzero) ∙ cong (invEq (fst e))
        (IsGroupHom.pres1 (snd e) ∙ sym h ∙ sym marks) ∙ retEq (fst e) fone)

    module M = N.B.With
      (JamesSuspension.Integral.injective 22 N.B.W (SquareOrder.EvenSquare.On.infinite 10 tt))

  abstract
    live : N.Live
    live h = T.rec Empty.isProp⊥ (λ p → detect (cong ∣_∣₂ (R.reflects p))) (Iso.fun ST.PathIdTrunc₀Iso h)

    test : N.Test
    test = M.mono (10 , refl) 28 (3 , refl)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (ν)
open import EighteenMiddleColumns using (H₁₃; module Twelve)
open EighteenLambdaInput using (f; g; h; module R; first; last; left; middle; right)
open NuSquareJoinLive using (module N; test; live)
import HigherStems.Toda as Toda
import TodaCongruence
open import Cubical.HITs.Susp using (suspFun∙)
open ST using (∣_∣₂)

module Low = Toda.Bracket (ν 8) R.g (σ 14)

Marked = T.∥ Σ[ x ∈ Low.Classes ] Low.Member x × (¬ isInKer H₁₃ x) ∥₁

private
  module A = N.For (fst g) (fst h)
  abstract
    witness : A.Witness
    witness = T.rec2 T.squash₁ (λ p q → A.Given.detect
      (λ a i → fst (p i) a) (λ z i → fst (q i) z) test live)
      (Iso.fun ST.PathIdTrunc₀Iso first) (Iso.fun ST.PathIdTrunc₀Iso last)

    change : (x : Low.Classes) → A.Br.Member x → Low.Member x
    change = TodaCongruence.At.along (suspFun∙ (fst f)) (ν 8)
      (suspFun∙ (fst g)) R.g (suspFun∙ (fst h)) (σ 14) left middle right

abstract
  marked : Marked
  marked = T.map (λ { (x , m , d) → x , change x m , λ p → d (Twelve.exact x p) }) witness
