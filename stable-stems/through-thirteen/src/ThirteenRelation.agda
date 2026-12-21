{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenRelation where

-- The tenth-stem identity W₁₁ = 3σ₁₁ν₁₈ identifies the relation r
-- as E(σ₈ν₁₅²). The top octonionic coordinate ν₁₅² survives E₈,
-- because each element in the kernel reads twice a sixth-stem class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import IndexedSuspension using (pack; raise; same)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import StableStems.Range using (module Stem)
open import LowProducts using (ν; ν²; ν·ν; module νν; module StableRight)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSixth using (sixth-stem; sixth-stem-at-one)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import BS3OctonionicProjection using (projection)
open import SuspensionComposition using (iterate; module Post)
open import ThirteenJames using (A₈; A₉; A₁₁; E₈; E₉; E₁₀)
open import ThirteenPresentation using (relation; suspends; unique)
open import ThirteenDescent using (eight)
open import ThirteenColumns using (module W₁₁)
import TenthDetection as Tenth
import NullHopf as P
import OctonionicSquare as O
import OctonionicSplitting as Oct
import StemSeven.Signs as Signs
import NineKernel as K
import ZetaTail
import MarkedLift
open IsGroupHom
open S using (∣_∣₂)

F = Stem.G 6 7
u : fst F
u = ∣ ν 10 ∘∙ ν 13 ∣₂
post : GroupHom F A₈
post = π'∘∙Hom 20 projection
column = compGroupHom post E₈

private
  module A = GroupStr (snd A₈)
  module B = GroupStr (snd A₉)
  module C = GroupStr (snd A₁₁)
  module V = GroupStr (snd F)
  module L = Chart 1 F (sixth-stem 7)
  b = StableRight.precompose 3 16 (ν 16) (S₊∙ 11)
  h = iterate 20 7 3

  opaque
    left : (k : ℕ) → pack (k + 10) (suc (k + 6)) (νν.left k) ≡
      pack (4 + (k + 6)) (4 + (k + 3)) (ν (3 + k))
    left zero = refl
    left (suc k) = cong raise (left k)

    right : (k : ℕ) → pack (suc (k + 12)) (k + 10) (νν.right k) ≡
      pack (7 + (k + 6)) (7 + (k + 3)) (ν (6 + k))
    right zero = refl
    right (suc k) = cong raise (right k)

    mark : L.generator ≡ u
    mark = sixth-stem-at-one 7 ∙ sym (ν·ν 7) ∙ cong ∣_∣₂
      (cong₂ _∘∙_ (same 17 14 (νν.left 7) (ν 10) (left 7))
        (same 20 17 (νν.right 7) (ν 13) (right 7)))

    square : fst h (fst post u) ≡ fst b P.s₁₁
    square = Post.natural 20 14 7 projection 3 u
      ∙ cong (fst (π'∘∙Hom 23 (σ 2))) (Post.natural 20 17 14 (ν 10) 3 ∣ ν 13 ∣₂)
      ∙ cong ∣_∣₂ (sym (∘∙-assoc (σ 2) (ν 13) (ν 16)))
      ∙ cong (fst b) (sym P.at-eleven)

    reduce : (f : GroupHom F A₁₁) (x : fst F) → pos 3 ℤ[ A₁₁ ]· fst f x ≡ fst f x
    reduce f x = cong (fst f x C.·_) (sym (homPresℤ· f x (pos 2))
      ∙ cong (fst f) (L.period x) ∙ pres1 (snd f)) ∙ C.·IdR _

opaque
  whitehead : fst h (fst post u) ≡ ∣ W₁₁.W.w ∘∙ ν 16 ∣₂
  whitehead = sym (reduce (compGroupHom post h) u) ∙ cong (pos 3 ℤ[ A₁₁ ]·_) square ∙ sym (homPresℤ· b P.s₁₁ (pos 3))
    ∙ cong (fst b) Tenth.Whitehead.eleven

  identifies : fst column u ≡ relation
  identifies = unique (fst column u) whitehead

read : GroupHom A₈ F
read = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (Oct.splitting 19)))
  (fst , makeIsGroupHom (λ _ _ → refl))

private
  e = fst (Oct.splitting 19)
  E₇ = suspMapπ'Hom {A = S₊∙ 7} 19
  module J = K.James.Degree 6 19
  module Z = ZetaTail.Column (compGroupHom J.attaching read) 1 (sixth-stem 7)
  module R = Signs.At F
  module At (g : S₊∙ 20 →∙ S₊∙ 14) where
    module Q = O.On 19 g
    opaque
      even : isInKer read Q.square
      even = R.zero (R.reverse (R.map read Q.coordinates))
        (cong fst (retEq e (pos 2 ℤ[ F ]· Q.top , GroupStr.inv (snd Q.D) Q.bottom)) ∙ L.period Q.top)

  opaque
    kills : isInKer (compGroupHom J.attaching read) L.generator
    kills = cong (fst (compGroupHom J.attaching read)) (sixth-stem-at-one 7)
      ∙ At.even (Stem.suspend 6 ν² 6)

    vanish : (x : fst A₈) → isInKer E₈ x → isInKer read x
    vanish x p = T.rec (V.is-set _ _) (λ { (v , t) → cong (fst read) (sym t) ∙ Z.zero kills v })
      (J.preimage (1 , refl) (0 , refl) x p)

  module M = MarkedLift.Descend E₈ eight read vanish

detect : GroupHom A₉ F
detect = M.hom

opaque
  section : (x : fst F) → fst detect (fst column x) ≡ x
  section x = M.along (fst post x)
    ∙ cong fst (cong (invEq e) (sym (Oct.formula 19 x (1π' 20)
        ∙ cong (fst post x A.·_) (pres1 (snd E₇)) ∙ A.·IdR _)) ∙ retEq e _)

  value : fst detect relation ≡ fst (fst (sixth-stem 7)) (1 , tt)
  value = cong (fst detect) (sym identifies) ∙ section u ∙ sym mark

  live : ¬ (relation ≡ B.1g)
  live p = fzero≠fone {k = 0} (sym (retEq (fst (sixth-stem 7)) (0 , tt))
    ∙ cong (invEq (fst (sixth-stem 7))) (pres1 (snd (sixth-stem 7))
      ∙ sym (pres1 (snd detect)) ∙ cong (fst detect) (sym p) ∙ value)
    ∙ retEq (fst (sixth-stem 7)) (1 , tt))

-- The reading of a suspension is its top octonionic coordinate.
along : (x : fst A₈) → fst detect (fst E₈ x) ≡ fst read x
along = M.along
