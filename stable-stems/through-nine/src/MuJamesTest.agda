{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuJamesTest where

-- For every Moore candidate the James image is read by a map a on Σ²K.
-- Its bottom class α in π₇(ΩS⁵) cannot be killed by four.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Relation.Nullary using (¬_)
open import UnstableClient using (six-two; six-three)
open import LowMooreAdjoint using (S; s; up; down; cancel)
open import LowMooreMu using (Candidate)
import LowMooreAttach
import LowMooreSource as Source
import JamesTest
import JamesFibreComparison as J
import NineGeometric as Geo
import MuBoundary
import MuJames
import MuJamesOrder

private
  A = π'Gr 5 (S₊∙ 2)
  U = π'Gr 6 (Ω (S₊∙ 5))
  r = π'∘∙Hom 5 HopfMap
  module Order = MuJamesOrder.On six-three six-two
  loop₃ = Geo.adj 10 1
  loop₅ = Geo.adj 10 3

  abstract
    loops : (u : S₊∙ 12 →∙ S₊∙ 3) → Iso.fun (fst loop₃) ∣ u ∣₂ ≡ ∣ down u ∣₂
    loops u = cong ∣_∣₂ (cong (Iso.inv e) (sym (cancel {X = S₊∙ 11} u) ∙ sym agrees) ∙ Iso.ret e d)
      where
      e : Iso (S₊∙ 11 →∙ Ω (S₊∙ 3)) (S₊∙ 12 →∙ S₊∙ 3)
      e = botᵣIso {A = S₊∙ 2} 11
      d : S₊∙ 11 →∙ Ω (S₊∙ 3)
      d = down {X = S₊∙ 11} u
      agrees : Iso.fun e d ≡ up d
      agrees i .fst north = north
      agrees i .fst south = north
      agrees i .fst (merid x k) = fst d x k
      agrees i .snd = refl

module On (h : JamesTest.James) (p : JamesTest.Agreement h) (c : Candidate) where
  module C = Candidate c
  private
    module B = MuBoundary.On h p
    module L = MuJames.On h (J.On.j h p) (λ _ → refl) C.t C.extension
      (C.Cone.Choice.restrict C.choice)
    open Geo.On h p using (H)
    open IsGroupHom
    abstract
      mark : L.x ≡ Order.image
      mark = cong (fst r) (LowMooreAttach.Extension.restrict C.attaching)

      four : pos 4 ℤ[ A ]· L.x ≡ 1π' 6
      four = cong (pos 4 ℤ[ A ]·_) mark
        ∙ sym (homPresℤ· r Source.ν′ (pos 4))
        ∙ cong (fst r) Source.four ∙ pres1 (snd r)

      survives : ¬ (pos 2 ℤ[ A ]· L.x ≡ 1π' 6)
      survives q = Order.survives (cong (pos 2 ℤ[ A ]·_) (sym mark) ∙ q)

  open L public using (a; α; factors)

  abstract
    fourth : ¬ (pos 4 ℤ[ U ]· α ≡ 1π' 7)
    fourth q = B.survives L.x survives four (L.obstruction (B.hit α q))

    read : Iso.fun (fst loop₅) (fst H ∣ C.μ₃ ∣₂) ≡ ∣ a ∘∙ s (s C.v) ∣₂
    read = Iso.sec (fst loop₅) (fst (B.F.A→B 10) (Iso.fun (fst loop₃) ∣ C.μ₃ ∣₂))
      ∙ cong (fst (B.F.A→B 10)) (loops C.μ₃ ∙ cong ∣_∣₂ C.adjoint)
      ∙ cong ∣_∣₂ (sym (∘∙-assoc h C.extension C.γ)
        ∙ cong (_∘∙ C.γ) factors ∙ ∘∙-assoc a C.Cone.top C.γ
        ∙ cong (a ∘∙_) C.lift-γ)

    reduce : fst H ∣ C.μ₃ ∣₂ ≡ 1π' 12 → ∣ a ∘∙ s (s C.v) ∣₂ ≡ 1π' 11
    reduce q = sym read ∙ cong (Iso.fun (fst loop₅)) q ∙ pres1 (snd loop₅)
