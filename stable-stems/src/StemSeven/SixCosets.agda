{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SixCosets where

-- Tripling kills the contribution from the kernel of the collapse.
-- Reversal then bounds the image of tripling by two. The kernel of
-- tripling contributes at most three more choices within a label.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (pred-≤-pred; _≤_)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; isConnectedSuspMap; botᵣ)
open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound using (precompose-surjection)
open import StemSeven.TripleEight using (triple)
open import StemSeven.JamesTop using (module J₂; module Real; module Top; collapse; projection;
  image; Reversal)
open J₂ using (stage; read)
open import StemSeven.JamesReversal using (reversal)
import StemSeven.JamesCyclicImage as Cyclic
import StemSeven.JamesResidual as R

open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemThree.FiniteFamilyBound using (ImageBound; image-via)
open import StemThree.GroupImageBound using (kernel-read; extension)
open import StemSeven.TripleTop using (Triples)
open import StemSeven.OddKernel using (Source)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.ThreeCosets as Lower

SixCosets = ImageBound 6 (fst R.residual)

private
  module W = GroupStr (snd R.C.Q)
  module T = GroupStr (snd (π'Gr 11 (S₊∙ 5)))
  open IsGroupHom

  module Flip (r : stage →∙ stage) (top : collapse ∘∙ r ≡ collapse)
    (letters : (u : fst stage) → fst read (fst r u) ≡ sym (fst read u)) where
    tr = π'∘∙Hom 10 r
    private
      adj : (S₊∙ 11 →∙ stage) → S₊∙ 12 →∙ S₊∙ 5
      adj f = botᵣ {A = S₊∙ 4} 11 (read ∘∙ f)

      inverse : (f : S₊∙ 11 →∙ stage) → adj (r ∘∙ f) ≡ -Π (adj f)
      inverse f k .fst north = north
      inverse f k .fst south = north
      inverse f k .fst (merid a i) = (letters (fst f a) ∙ cong sym (sym
        (cong-∙ (fst (adj f)) (merid a) (sym (merid (ptSn 11)))
          ∙ cong (fst read (fst f a) ∙_) (cong sym (snd (read ∘∙ f)))
          ∙ sym (rUnit _)))) k i
      inverse f k .snd = refl

    abstract
      plus : (x : π' 11 stage) → fst projection (fst tr x) ≡ fst projection x
      plus = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
        (sym (∘∙-assoc collapse r f) ∙ cong (_∘∙ f) top)

      minus : (x : π' 11 stage) → fst image (fst tr x) ≡ W.inv (fst image x)
      minus x = cong (fst R.residual) (step x) ∙ presinv (snd R.residual) _
        where
        step : (x : π' 11 stage) → fst Real.realize (fst tr x) ≡ T.inv (fst Real.realize x)
        step = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (inverse f)

  E₅ = suspMapπ'Hom {A = S₊∙ 5} 7
  E₆ = suspMapπ'Hom {A = S₊∙ 6} 8
  E₇ = suspMapπ'Hom {A = S₊∙ 7} 9
  suspensions = compGroupHom E₅ (compGroupHom E₆ E₇)

  abstract
    onto : isSurjective suspensions
    onto = compSurjective E₅ (compGroupHom E₆ E₇)
      (ST.elim (λ _ → isProp→isSet PT.squash₁) λ f →
        PT.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
          (isConnectedSuc→isSurjection {n = 1} (isConnectedSuspMap 7 4) f))
      (compSurjective E₆ E₇
        (ST.elim (λ _ → isProp→isSet PT.squash₁) λ f →
          PT.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
            (isConnectedSuc→isSurjection {n = 2} (isConnectedSuspMap 8 5) f))
        (ST.elim (λ _ → isProp→isSet PT.squash₁) λ f →
          PT.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
            (isConnectedSuc→isSurjection {n = 3} (isConnectedSuspMap 9 6) f)))

  G = π'Gr 10 (S₊∙ 8)
  three-top = compGroupHom projection (triple G (π'-comm 9 {A = S₊∙ 8}))

  H = π'Gr 10 stage
  module U = GroupStr (snd H)
  module V = GroupStr (snd G)
  module Q = GroupTheory R.C.Q
  q = compGroupHom (triple H (π'-comm 9 {A = stage})) image

  abstract
    scale : (x : fst H) → fst q x ≡ pos 3 ℤ[ R.C.Q ]· fst image x
    scale x = homPresℤ· image x (pos 3)

    kernel : (x : fst H) → isInKer projection x → isInKer q x
    kernel x p = scale x ∙ Lower.annihilate x p

  module A = Cyclic.Argument projection q kernel

  abstract
    square-from : Reversal → (x : fst H) → fst q x W.· fst q x ≡ W.1g
    square-from (r , top , letters) x = cong (fst q x W.·_)
      (A.transfer x (fst D.tr x) (sym (D.plus x)) ∙ flip-q) ∙ W.·InvR _
      where
      module D = Flip r top letters
      flip-q : fst q (fst D.tr x) ≡ W.inv (fst q x)
      flip-q = cong (fst image) (sym (homPresℤ· D.tr x (pos 3)))
        ∙ D.minus (pos 3 ℤ[ H ]· x)

    square : (x : fst H) → fst q x W.· fst q x ≡ W.1g
    square x = PT.rec (W.is-set _ _) (λ rev → square-from rev x) reversal

    reduce : (x : fst H) → pos 3 ℤ[ R.C.Q ]· fst q x ≡ fst q x
    reduce x = cong (fst q x W.·_) (cong (fst q x W.·_) (W.·IdR (fst q x))
      ∙ square x) ∙ W.·IdR (fst q x)

    kernel-three : (x : fst H) → isInKer three-top x → isInKer q x
    kernel-three x p = sym (homPresℤ· q x (pos 3) ∙ reduce x)
      ∙ kernel (pos 3 ℤ[ H ]· x) (homPresℤ· projection x (pos 3) ∙ p)

    -- The difference between the reversed word and the original has
    -- zero top projection and reads as −2z, equal to z when 3z = 0.
    subtract : Reversal → (x : fst H) → isInKer q x →
      Σ[ y ∈ Ker projection ] fst image (fst y) ≡ fst image x
    subtract (r , top , letters) x p = (u , proj) , eq
      where
      module D = Flip r top letters
      z : fst R.C.Q
      z = fst image x
      u : fst H
      u = fst D.tr x U.· U.inv x
      proj : isInKer projection u
      proj = pres· (snd projection) (fst D.tr x) (U.inv x)
        ∙ cong₂ V._·_ (D.plus x) (presinv (snd projection) x) ∙ V.·InvR _
      null : z W.· (z W.· z) ≡ W.1g
      null = sym (cong (z W.·_) (cong (z W.·_) (W.·IdR z))) ∙ sym (scale x) ∙ p
      eq : fst image u ≡ z
      eq = pres· (snd image) (fst D.tr x) (U.inv x)
        ∙ cong₂ W._·_ (D.minus x) (presinv (snd image) x)
        ∙ sym (Q.invDistr z z) ∙ cong W.inv (Q.invUniqueR {g = z} {h = z W.· z} null) ∙ Q.invInv z

    within : ImageBound 3 (kernel-read image q)
    within = image-via (kernel-read image q) (kernel-read image projection)
      (λ { (x , p) → PT.map (λ rev → subtract rev x p) reversal }) Lower.three

  module B = Cyclic.Argument three-top q kernel-three

  module Apply (a : π' 8 (S₊∙ 5)) (cover : Triples a) where
    abstract
      powers : (x : π' 11 stage) → PT.∥ Σ[ m ∈ ℕ ] (m ≤ 7)
        × (fst three-top x ≡ pos m ℤ[ G ]· fst suspensions a) ∥₁
      powers x = PT.rec PT.squash₁ (λ { (v , p) → PT.map
        (λ { (i , eq) → fst i , pred-≤-pred (<ᵗ→< {fst i} {8} (snd i)) ,
          cong (pos 3 ℤ[ G ]·_) (sym p) ∙ sym (homPresℤ· suspensions v (pos 3))
          ∙ cong (fst suspensions) eq ∙ homPresℤ· suspensions a (pos (fst i)) })
        (cover v) }) (onto (fst projection x))

      tripled : ImageBound 2 (fst q)
      tripled = B.Given.bound square 7 (fst suspensions a) powers

      gives : SixCosets
      gives = precompose-surjection {m = 6} (fst R.residual) (fst Real.realize)
        (Real.onto (0 , refl)) (extension image q tripled within)

abstract
  six : (a : π' 8 (S₊∙ 5)) → Triples a → SixCosets
  six = Apply.gives

  -- The exponent argument uses only the reversal and the attaching
  -- coefficient, independently of the cyclicity of the tripled image.
  six-zero : (u : fst Source) → pos 6 ℤ[ R.C.Q ]· fst R.residual u ≡ W.1g
  six-zero u = PT.rec (W.is-set _ _) (λ { (x , p) →
    multiply R.C.Q (fst R.residual u) 2 3
      ∙ cong (pos 2 ℤ[ R.C.Q ]·_) (cong (pos 3 ℤ[ R.C.Q ]·_)
        (cong (fst R.residual) (sym p)) ∙ sym (scale x))
      ∙ cong (fst q x W.·_) (W.·IdR (fst q x)) ∙ square x })
    (Real.onto (0 , refl) u)

  tripled : (a : π' 8 (S₊∙ 5)) → Triples a →
    ImageBound 2 (λ u → pos 3 ℤ[ R.C.Q ]· fst R.residual u)
  tripled a cover = image-via (λ u → pos 3 ℤ[ R.C.Q ]· fst R.residual u) (fst q)
    (λ u → PT.map (λ { (x , p) → x , scale x
      ∙ cong (pos 3 ℤ[ R.C.Q ]·_) (cong (fst R.residual) p) }) (Real.onto (0 , refl) u))
    (Apply.tripled a cover)
