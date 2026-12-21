{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeOddImage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-identityʳ; ·-comm; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension-from-lift)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

-- A scaled form of the image estimate for an attachment. Only the
-- lower part needs to be bounded after mapping into the cone.
open import Cubical.Foundations.Equiv using (compEquiv; idEquiv; invEquiv)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemSeven.PairCollapse using (pair)
open import StemSeven.NineRunExcision using (up; quotient)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.GroupImageBound using (extension; kernel-read)
open import CircleLayer using (S; first)
open import ScaledExcision using (Small; move; trivial)
open import NuConeExact using (Cν; Cone; bottom; inc)
open import ConePairClearance using (natural)
import CircleLayer as Base
import LongMoorePairs as Old

module Sequence {A B C : Group₀} (comm : Comm B) (i : GroupHom A B) (q : GroupHom B C)
    (exact : (x : fst B) → isInKer q x → isInIm i x) where
  abstract
    combine : (d e l h : ℕ) (f : GroupHom B Cone) → ImageBound l (fst f ∘ fst i ∘ (pos d ℤ[ A ]·_)) →
      Small e h C → ImageBound (h · l) (fst f ∘ (pos (d · e) ℤ[ B ]·_))
    combine d e l h f low high = extension H Q above below
      where
      H : GroupHom B Cone
      H = compGroupHom (Torsion.scale B comm (d · e)) f
      Q : GroupHom B C
      Q = compGroupHom (Torsion.scale B comm e) q

      above : ImageBound h (fst Q)
      above = image-via (fst Q) (pos e ℤ[ C ]·_)
        (λ x → T.∣ fst q x , sym (homPresℤ· q x (pos e)) ∣₁) high

      below : ImageBound l (kernel-read H Q)
      below = image-via (kernel-read H Q) (fst f ∘ fst i ∘ (pos d ℤ[ A ]·_))
        (λ { (x , z) → T.map (λ { (y , p) → y , cong (fst f) (homPresℤ· i y (pos d)
          ∙ cong (pos d ℤ[ B ]·_) p ∙ sym (multiply B x d e)) }) (exact (pos e ℤ[ B ]· x) z) })
        low

Size : ℕ → ℕ → Type₀ → Type₀
Size d k A = (f : S A →∙ Cν) → ImageBound k (fst (π'∘∙Hom 27 f) ∘ (pos d ℤ[ π'Gr 27 (S A) ]·_))

module Pair (n : ℕ) {A : Type₀} (a : S₊ (4 + n) → A) (b : S₊ (5 + n) → P.cofib a)
  (c : isConnected 4 A) where
  open Base.Pair n a b c hiding (carry)
  module Seq = Sequence (π'-comm 26 {A = S B}) (π'∘∙Hom 27 i) (π'∘∙Hom 27 E.j) E.kernel
  abstract
    carry : (d e l h : ℕ) → Size d l A → Small e h (π'Gr 27 Y) → Size (d · e) (h · l) B
    carry d e l h low high post = Seq.combine d e l h (π'∘∙Hom 27 post)
      (image-via _ (fst (π'∘∙Hom 27 (post ∘∙ i)) ∘ (pos d ℤ[ π'Gr 27 (S A) ]·_))
        (λ x → T.∣ x , sym (natural i post (pos d ℤ[ π'Gr 27 (S A) ]· x)) ∣₁) (low (post ∘∙ i)))
      (move Y (compEquiv (quotient 13 f (pair a b)) (invEquiv (quotient 13 g (idEquiv _))))
        (isConnectedSubtr 2 3 (Old.bottom (13 + n) (up 13 g))) high (pt E.Y))

open import StemSeven.EnhancedChain using (Enhanced)
open import SevenIncidence using (Long)
open import EightIncidence using (Model; stages)
import CircleSixPair
import CirclePairBounds as B
import CircleAssembly
import CircleEvenFactors as Even
import CircleStableImage as Source
import CircleFourth as Fourth
import EnhancedDegrees as D
import MooreCounts as C
import ConeThreeCells as Cells

module On (s : Model) where
  open Model s using (earlier; a₁₅)
  open Long earlier using (e; a₁₁; a₁₂; a₁₃; a₁₄)
  open Enhanced e using (a₆; a₇; a₈; a₉; a₁₀)
  open CircleAssembly.On s using (module A₃; module A₄; module A₅; module A₆; module A₇; module A₈; module M)
  module P₄ = Pair 2 a₆ a₇ A₃.next
  module P₅ = Pair 4 a₈ a₉ A₄.next
  module P₆ = Pair 6 a₁₀ a₁₁ A₅.next
  module P₇ = Pair 8 a₁₂ a₁₃ A₆.next
  module P₈ = Pair 10 a₁₄ a₁₅ A₇.next
  module R = Source.On.R s
  K = π'Gr 27 (S A₈.B)
  post = π'∘∙Hom 27 (inc ∘∙ R.f)

  abstract
    three : Size 8 1 A₃.B
    three f = C.constant {G = Cone} _ (Cells.On.clear s f)

    four : Size 64 1 A₄.B
    four = P₄.carry 8 8 1 1 three (Even.four A₄.g M.degree₄)

    five : Size 64 1 A₅.B
    five = P₅.carry 64 1 1 1 four (trivial (π'Gr 27 A₅.Y) (B.Five.bound A₅.g (D.On.five e)))

    six : Size 128 3 A₆.B
    six = P₆.carry 64 2 1 3 five (Even.Six.count A₆.g (CircleSixPair.On.pointed earlier))

    seven : Size 128 3 A₇.B
    seven = P₇.carry 128 1 3 1 six (trivial (π'Gr 27 A₇.Y) (B.Seven.bound A₇.g (Long.pointed earlier)))

    eight : Size 1024 3 A₈.B
    eight = P₈.carry 128 8 3 1 seven (Even.eight A₈.g (Model.pointed s))

    image : ImageBound 3 ((pos 1024 ℤ[ Cone ]·_) ∘ fst Fourth.low)
    image = image-via _ (fst post ∘ (pos 1024 ℤ[ K ]·_))
      (λ x → T.map (λ { (v , t) → v , homPresℤ· post v (pos 1024)
        ∙ cong (pos 1024 ℤ[ Cone ]·_) (sym (natural R.f inc v) ∙ cong (fst bottom) t) }) (R.factors x))
      (eight (inc ∘∙ R.f))

abstract
  image : ImageBound 3 ((pos 1024 ℤ[ Cone ]·_) ∘ fst Fourth.low)
  image = T.rec (isPropImageBound _ _) On.image stages

  fourth : ImageBound 3 ((pos 1024 ℤ[ Cone ]·_) ∘ fst Fourth.test)
  fourth = image-via _ ((pos 1024 ℤ[ Cone ]·_) ∘ fst Fourth.low)
    (λ x → T.∣ Fourth.project x , cong (pos 1024 ℤ[ Cone ]·_) (sym (Fourth.compare x)) ∣₁) image
