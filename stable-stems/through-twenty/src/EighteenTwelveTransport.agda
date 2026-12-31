{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTwelveTransport where

-- Compare the selected S¹² bracket with the reverse ν* bracket.
-- The three suspensions introduce a sign, while the 126-fold
-- scalar goes from the last map to the middle one.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)

private module NegativeTodaMultiple where
  -- A right multiple of ⟨f,−2g,h⟩ slides to the middle
  -- when the last map is a suspension.
  open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; -Π; π'-comm)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import DoubledCone using (module LevelAt)
  import HigherStems.Toda as Toda
  import HigherStems.TodaNaturality as Natural
  import TodaTailMultiple
  import TodaLifting
  open ST using (∣_∣₂)
  open IsGroupHom

  abstract
    marked : {n : ℕ} {Y : Pointed₀} (g : S₊∙ (suc n) →∙ Y) (k : ℕ) →
      ∣ g ∘∙ (-Π (degree n k)) ∣₂ ≡ GroupStr.inv (snd (π'Gr n Y)) (pos k ℤ[ π'Gr n Y ]· ∣ g ∣₂)
    marked {n} {Y} g k = presinv (snd (π'∘∙Hom n g)) ∣ degree n k ∣₂
      ∙ cong (GroupStr.inv (snd (π'Gr n Y))) (source-degree n k g)

  module At {n m : ℕ} {Y Z : Pointed₀} (f : Y →∙ Z)
      (g : S₊∙ (suc (suc n)) →∙ Y) (u : S₊∙ (suc m) →∙ S₊∙ (suc n)) (k : ℕ) where
    h = suspMap m u
    a = g ∘∙ (-Π (LevelAt.two n))
    b = g ∘∙ (-Π (degree (suc n) (k · 2)))
    module A = Toda.Bracket f a h
    module B = Toda.Bracket f b h
    W = π'Gr (suc (suc m)) Z
    private
      X = π'Gr (suc n) Y
      module G = GroupStr (snd X)
      d = degree (suc n) k
      module N = TodaTailMultiple.On f a h k using (module Q; module Take; scale)
      module L = Natural.SameRightClass f a (h ∘∙ degree (suc m) k) (d ∘∙ h) using (member)
      module R = TodaLifting.Right f a d h using (member)
      scale = Torsion.scale X (π'-comm n {A = Y}) k

      abstract
        move : ∣ a ∘∙ d ∣₂ ≡ ∣ b ∣₂
        move = source-degree (suc n) k a
          ∙ cong (fst scale) (presinv (snd (π'∘∙Hom (suc n) g)) ∣ LevelAt.two n ∣₂
            ∙ cong G.inv (cong ∣_∣₂ (LevelAt.double n g)
              ∙ cong (∣ g ∣₂ G.·_) (sym (G.·IdR ∣ g ∣₂))))
          ∙ presinv (snd scale) (pos 2 ℤ[ X ]· ∣ g ∣₂)
          ∙ cong G.inv (sym (multiply X ∣ g ∣₂ k 2)) ∙ sym (marked g (k · 2))

    abstract
      send : (x : fst W) → A.Member x → B.Member (pos k ℤ[ W ]· x)
      send x p =
        let y = pos k ℤ[ W ]· x
            z = L.member (source-degree (suc m) k h ∙ sym (target-degree u k))
              y (subst N.Q.B.K.Member (N.scale x) (N.Take.member x p))
        in T.rec T.squash₁ (λ e → subst (λ v → Toda.Bracket.Member f v h y) e (R.member y z))
          (Iso.fun ST.PathIdTrunc₀Iso move)

open import Cubical.Data.Sigma using (_×_)
open import Cubical.Homotopy.Group.Base using (π'Gr; -Π)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (ν)
open import SuspensionComposition using (raise; iterate)
open import ReadSuspensions using (on-map)
open import NuStarStageReading using (sigma; nu)
open import EighteenTwelveBracket using (a; b; c; d; module P; M)
open import EighteenUpperColumns using (A₁₇)
import DoubledCone
import StableTodaLift
private module Mult = NegativeTodaMultiple using (module At; marked)
import NuStarEvenLift as Even
import NuStarMirrorRead as Read
import HigherStems.Toda as Br
import TodaCoset
open ST using (∣_∣₂)
open IsGroupHom

X = π'Gr 32 (S₊∙ 15)
module G = GroupStr (snd X)
up = iterate 29 11 3
initial = Read.initial
f = ν 10
g = σ 9
h = σ 16
module N = Mult.At f g (σ 15) 126
module C = TodaCoset.For f N.b h
private
  module A = StableTodaLift.Raise a (b ∘∙ d) c using (odd)
  e = iterate 21 14 3
  module R = GroupStr (snd (π'Gr 24 (S₊∙ 18)))

  abstract
    shift : ∣ raise 21 14 3 (b ∘∙ d) ∣₂ ≡ ∣ N.b ∣₂
    shift = sym (on-map 21 14 3 (b ∘∙ d)) ∙ cong (fst e) (Mult.marked b 252)
      ∙ presinv (snd e) (pos 252 ℤ[ π'Gr 21 (S₊∙ 15) ]· ∣ b ∣₂)
      ∙ cong R.inv (homPresℤ· e ∣ b ∣₂ (pos 252)
        ∙ cong (pos 252 ℤ[ π'Gr 24 (S₊∙ 18) ]·_) (on-map 21 14 3 b))
      ∙ sym (Mult.marked g 252)

abstract
  transport-member : (x : fst M) → P.Member x → N.B.Member (G.inv (fst up x))
  transport-member x p = T.rec T.squash₁ (λ t →
    subst (λ u → Br.Bracket.Member f u h (G.inv (fst up x))) t (A.odd 1 x p))
    (Iso.fun ST.PathIdTrunc₀Iso shift)

  reference : T.∥ Σ[ x ∈ fst X ] N.B.Member (pos 126 ℤ[ X ]· x) ×
    (pos 63 ℤ[ A₁₇ ]· fst initial x ≡ Even.selected) ∥₁
  reference = T.map (λ { (x , m , q) → x , N.send x
    (transport (λ i → Br.Bracket.Member (nu 10 (~ i))
      (sigma 9 (~ i) ∘∙ (-Π (DoubledCone.LevelAt.two 23))) (sigma 16 (~ i)) x) m) , q }) Even.reverse
