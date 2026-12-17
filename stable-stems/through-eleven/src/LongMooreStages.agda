{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LongMooreStages where

private
  module LongMooreMiddle where
    -- The degree-five attachment acts invertibly on the third stable stem.
    import Cubical.HITs.Pushout as P
    open import Cubical.Foundations.Prelude
    import Cubical.Foundations.HLevels
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Data.Int using (pos; isIntegralℤ)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    open import Cubical.HITs.Sn.Degree using (degree; degreeConst; degreeComp; degree∥₂Iso)
    open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Connected using (isConnectedFunSubtr; isConnectedSubtr)
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isSurjective)
    open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import HopfKernel.AttachmentKernel using (post-surjective)
    open import StemSeven.CircleExponents using (Exponent; four)
    open import StableStems.Range using (module Stem)
    open import SuspendedClasses using (pointed)
    import StemSeven.MooreCone as Cone

    open import EnhancedDegrees using (module DegreeFive; first; second; third; fourth; fifth; sixth)
    open import CellObstruction using (Degree)
    import CellExponent
    import LongMooreTop

    private
      open IsGroupHom
      A = S₊∙ 13
      abstract
        two : Exponent 1 (π'Gr 16 A)
        two = fourth 7
    module For (f : S₊ 13 → S₊ 13) (at : f (ptSn 13) ≡ ptSn 13)
      (d : Degree 12 (f , at) 5) where
      open Cone.On 12 f
      private
        r = π'∘∙Hom {A = A} {B = A} 15 (f , at)
        c = Q.fib→A 15
        a = π'∘∙Hom 15 rim
        b = Q.A→B 16

        adjust : X ≃∙ A
        adjust = Cubical.Foundations.Equiv.idEquiv _ , at

        abstract
          mono : isInjective r
          mono x p = sym (DegreeFive.Map.involution 11 14 (8 , refl) (f , at) d (third 8) x)
            ∙ cong (fst r) p ∙ pres1 (snd r)
          square : (x : π' 16 A) → fst r x ≡ fst (fst (π'Iso 15 adjust)) (fst c (fst a x))
          square = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂
            (cong (_∘∙ u) (ΣPathP (refl , Cubical.Foundations.GroupoidLaws.lUnit at
              ∙ cong (_∙ at) (rUnit refl)))
              ∙ ∘∙-assoc (≃∙map adjust) ((fst , refl) ∘∙ rim) u
              ∙ cong (≃∙map adjust ∘∙_) (∘∙-assoc (fst , refl) rim u))

          onto : isSurjective b
          onto x = Q.Ker-B→fib⊂Im-A→B 15 x
            (T.rec (ST.squash₂ _ _) (λ { (u , p) →
              sym p ∙ cong (fst a) (mono u (square u ∙ cong (fst (fst (π'Iso 15 adjust)))
                (cong (fst c) p ∙ Q.Im-B→fib⊂Ker-fib→A 15 _ T.∣ x , refl ∣₁)
                ∙ pres1 (snd (π'Iso 15 adjust)))) ∙ pres1 (snd a) })
              (post-surjective 15 rim (isConnectedFunSubtr 17 8 _ connected) (fst (Q.B→fib 15) x)))

      abstract
        bound : Exponent 1 (π'Gr 16 Y)
        bound x = T.rec (ST.squash₂ _ _) (λ { (v , p) →
          cong (pos 1 ℤ[ π'Gr 16 Y ]·_) (sym p) ∙ sym (homPresℤ· b v (pos 1))
            ∙ cong (fst b) (small v) ∙ pres1 (snd b) }) (onto x)
          where
          j : Cubical.Algebra.Group.Morphisms.GroupEquiv (π'Gr 16 X) (π'Gr 16 A)
          j = π'Iso 16 adjust
          small : Exponent 1 (π'Gr 16 X)
          small v = isoFunInjective (Cubical.Foundations.Equiv.equivToIso (fst j)) _ _
            (homPresℤ· (GroupEquiv→GroupHom j) v (pos 1) ∙ two _ ∙ sym (pres1 (snd j)))

    module Lower (f : S₊ 11 → S₊ 11) (p : f (ptSn 11) ≡ ptSn 11) where
      module A₁ = CellExponent.At {S₊∙ 11} 4 f (isConnectedSubtr 8 4 (sphereConnected 11))
      module B = A₁.Exact 16 11 7 refl (sphereConnected 11) A₁.connected p
      bound : Exponent 2 (π'Gr 16 (P.cofib∙ f))
      bound = B.bound 2 1 (sixth 3) (fifth 5)

    module Upper (f : S₊ 15 → S₊ 15) (p : f (ptSn 15) ≡ ptSn 15) where
      module A₁ = CellExponent.At {S₊∙ 15} 8 f (isConnectedSubtr 8 8 (sphereConnected 15))
      module B = A₁.Exact 16 11 7 refl (isConnectedSubtr 12 4 (sphereConnected 15)) A₁.connected p
      bound : Exponent 4 (π'Gr 16 (P.cofib∙ f))
      bound = B.bound 2 2 (second 11) (first 13)

-- The five successive pairs of cells in the quotient by the
-- four-skeleton. Only the bottom pair contributes at three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEquiv; idEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.NineRunExcision using (up; quotient)
open import StemSeven.CircleExponents using (Exponent; four; five)
open import StemSeven.PairCollapse using (collapse)
open import StemSeven.EnhancedChain using (Enhanced)
open import StemSeven.ProjectiveExtension using (L; power)
open import SevenIncidence using (Long)
open import LongMoorePairs
import EnhancedDegrees as D
import TwoCellFactor as Cell
import SevenReflection
import CellPowers
import LongMooreBottom as Low
private module Mid = LongMooreMiddle
import LongMooreTop as High

module Initial {X : Type₀} (a₄ : S₊ 4 → X) (a₅ : S₊ 5 → P.cofib a₄) where
  g : S₊ 5 → S₊ 5
  g = collapse ∘ a₅
  U₁₀ = P.cofib g
  m₁₀ : P.cofib a₅ → U₁₀
  m₁₀ = Cell.Along.map a₅ collapse

  abstract
    factor : (f : P.cofib a₅ → L) → CellPowers.Vanishes {X = X} (λ x → f (P.inr (P.inr x))) →
      T.∥ Σ[ h ∈ (U₁₀ → L) ] f ≡ h ∘ m₁₀ ∥₁
    factor f low = Cell.Along.factor a₅ collapse f
      (T.map (λ { (h , p) → h , funExt p }) (CellPowers.Cell.factor a₄ (f ∘ P.inr) low))

module On (s : Long) where
  open Long s
  open Enhanced e using (a₃; a₄; a₅; a₆; a₇; a₈; a₉; a₁₀)
  module B = Initial a₄ a₅
  module A₇ = Cell.Along a₆ B.m₁₀
  module A₈ = Cell.Along a₇ A₇.map
  module A₉ = Cell.Along a₈ A₈.map
  module A₁₀ = Cell.Along a₉ A₉.map
  module A₁₁ = Cell.Along a₁₀ A₁₀.map
  module A₁₂ = Cell.Along a₁₁ A₁₁.map
  module A₁₃ = Cell.Along a₁₂ A₁₂.map
  module A₁₄ = Cell.Along a₁₃ A₁₃.map
  module U = Pair 0 (B.m₁₀ ∘ a₆) (A₇.map ∘ a₇) (bottom 0 B.g)
  module V = Pair 2 (A₈.map ∘ a₈) (A₉.map ∘ a₉) U.next
  module W = Pair 4 (A₁₀.map ∘ a₁₀) (A₁₁.map ∘ a₁₁) V.next
  module Z = Pair 6 (A₁₂.map ∘ a₁₂) (A₁₃.map ∘ a₁₃) W.next

  X = S Z.B
  project : P.cofib a₁₃ → L
  project x = fst (read (P.inr x))
  private
    top₉ : (x : P.cofib a₈) → collapse (A₉.map x) ≡ collapse x
    top₉ (P.inl _) = refl
    top₉ (P.inr _) = refl
    top₉ (P.push z i) = refl

    top₁₃ : (x : P.cofib a₁₂) → collapse (A₁₃.map x) ≡ collapse x
    top₁₃ (P.inl _) = refl
    top₁₃ (P.inr _) = refl
    top₁₃ (P.push z i) = refl

    abstract
      five-pair : Exponent 1 (π'Gr 16 V.Y)
      five-pair = subst (λ u → Exponent 1 (π'Gr 16 (P.cofib∙ (up 4 u))))
        (sym (funExt (top₉ ∘ a₉))) λ x → T.rec (ST.squash₂ _ _) (λ { (p , d) →
          Mid.For.bound (up 4 (collapse ∘ a₉)) refl
            (D.suspend-degree 4 8 5 (collapse ∘ a₉ , p) d) x }) (D.On.five e)

      seven-pair : Exponent 7 (π'Gr 16 Z.Y)
      seven-pair = subst (λ u → Exponent 7 (π'Gr 16 (P.cofib∙ (up 4 u))))
        (sym (funExt (top₁₃ ∘ a₁₃))) λ x → T.rec (ST.squash₂ _ _) (λ { (p , d) →
          High.top (up 4 (collapse ∘ a₁₃) , refl) 7
            (D.suspend-degree 4 12 7 (collapse ∘ a₁₃ , p) d) x }) pointed

      kill : CellPowers.Period 4 (P.cofib a₃)
      kill = CellPowers.step 2 2 2 a₃ (CellPowers.sphere 2 2 four) five

  abstract
    factor : T.∥ Σ[ h ∈ (Z.B → L) ] power 4 ∘ project ≡ h ∘ A₁₄.map ∥₁
    factor = A₁₄.factor (power 4 ∘ project) (A₁₃.factor _ (A₁₂.factor _ (A₁₁.factor _
      (A₁₀.factor _ (A₉.factor _ (A₈.factor _ (A₇.factor _ (B.factor _
        (kill (λ z → project (P.inr (P.inr (P.inr (P.inr (P.inr
          (P.inr (P.inr (P.inr (P.inr (P.inr z))))))))))))))))))))

    bound : GroupEquiv (ℤGroup/ 240) Low.A → Exponent 2 (π'Gr 16 (S₊∙ 9)) → Small 8960 X
    bound h p = Z.carry 1280 7 (W.carry 320 4 (V.carry 320 1 (U.carry 160 2
      (move 160 (invEquiv (quotient 4 B.g (idEquiv _)))
        (isConnectedSubtr 2 3 (bottom 4 (up 4 B.g))) (pt (P.cofib∙ (up 4 B.g))) (Low.On.bound h p (up 4 B.g)) (pt (S B.U₁₀)))
      (Mid.Lower.bound (up 4 U.g) refl)) five-pair)
      (Mid.Upper.bound (up 4 W.g) refl)) seven-pair
