{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighthSuspension where

-- A lost class outside the Whitehead image makes the exceptional
-- comparison term inject into π₂₂S⁸. A second lost class, now
-- inside that image, detects the next James boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv;
  compGroupHom; compGroupEquiv; GroupIso→GroupEquiv; invGroupIso)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import ThreeByThree using (send; Period; Reflects)
open import ChosenCharts using (C)
open import RelativeMultiple using (Killed)
open import MultipleLift using (Divides; module By)
open import StemSeven.TorsionTransfer using (inverse)
open import EightLetterComparison using (James; Agreement)
open import EightLetterFibre using (X)
import EightLetterFibre
import EightLetterGenerator
import EighthCorrection
import CubicSeparation
import CubicBoundaryTransfer as B
import LoopHopf
open IsGroupHom

A = π'Gr 21 X
U = π'Gr 21 (S₊∙ 15)
Z = π'Gr 23 (S₊∙ 17)
E = suspMapπ'Hom {A = X} 21
next = suspMapπ'Hom {A = X} 22

module On (h : James) (p : Agreement h) (P : GroupHom U A) (z : fst A)
    (outside : ¬ isInIm P z)
    (hit : isInIm (compGroupHom P (EightLetterFibre.On.include h p))
      (fst (EightLetterFibre.On.include h p) z)) where
  open EightLetterFibre.On h p using (module F; module G; j; include)
  module M = EightLetterGenerator.On h p
  module L = LoopHopf.Between X (S₊∙ 16)
  module Low = L.With h j (λ _ → refl) 21
  private module High = L.With h j (λ _ → refl) 22
  correction = G.fib→A 21
  δ = F.B→fib 21

  private
    module V = CubicSeparation.At correction P include (G.Ker-A→B⊂Im-fib→A 21) z outside hit
    module V₀ (a : fst M.H) (onto : isSurjective (M.L.powers a)) = V.By (M.L.powers a) onto

    module T₀ = B.Exact (π'-comm 21 {A = F.fib})
      (F.B→fib 22) (F.fib→A 22) (F.A→B 22) δ
      (F.Ker-fib→A⊂Im-B→fib 22) (F.Ker-A→B⊂Im-fib→A 22)
      (F.Im-fib→A⊂Ker-A→B 22) (F.Im-A→B⊂Ker-B→fib 21)
    module R = By 3

  abstract
    chart : T.∥ GroupEquiv (C 3) M.H ∥₁
    chart = T.map (λ { (a , t) → V₀.chart a t }) M.generates

    gap : isContr (π' 23 G.fib)
    gap = EighthCorrection.On.gap h p chart

    inject : isInjective correction
    inject x t = T.rec (S.squash₂ _ _) (λ { (a , s) → V₀.inject a s x t }) M.generates

    comparison : Divides 3 High.include
    comparison = R.equivalence (BijectionIsoToGroupEquiv
      (record { fun = High.include ; inj = λ x t → T.rec (S.squash₂ _ _) (λ { (v , q) →
          sym q ∙ cong (fst (G.fib→A 22)) (isContr→isProp gap _ _) ∙ pres1 (snd (G.fib→A 22)) })
          (G.Ker-A→B⊂Im-fib→A 22 x t)
        ; surj = λ y → G.Ker-B→fib⊂Im-A→B 21 y (inject _ (G.Im-B→fib⊂Ker-fib→A 21 _
            T.∣ y , refl ∣₁)) }))

    reflect : (e : GroupEquiv (C 240) Z) (y : fst U) → Period 3 A (fst P y) →
      ¬ isInKer P y → isInKer E (fst P y) → Reflects 3 δ
    reflect e y t live r = B.Cyclic.reflect δ 239 80 refl (inverse 3 80 2 53 refl)
      (compGroupEquiv e (GroupIso→GroupEquiv (invGroupIso (L.Target.adj 22))))
      (fst include (fst P y)) (send {n = 3} include _ t)
      (λ eq → live (T.rec (S.squash₂ _ _) (λ { (a , s) → V₀.preserve a s y eq }) M.generates))
      (F.Ker-fib→A⊂Im-B→fib 21 _ (Low.lower (fst P y) ∙ cong (fst (L.Source.down 21)) r
        ∙ pres1 (snd (L.Source.down 21))))

    square : Killed 2 (π'Gr 24 (S₊∙ 17)) → Reflects 3 δ → Divides 3 next
    square kill det = R.identify (compGroupHom High.include
      (compGroupHom High.project (L.Source.up 22))) next (λ x → sym (High.square x))
      (R.compose High.include (compGroupHom High.project (L.Source.up 22)) comparison
        (R.compose High.project (L.Source.up 22)
          (T₀.divide 2 (inverse 2 3 1 1 refl) bound det)
          (R.equivalence (GroupIso→GroupEquiv (L.Source.adj 22)))))
      where
      bound : Killed 2 (π'Gr 23 (Ω (S₊∙ 17)))
      bound x = isoFunInjective (fst (L.Target.adj 23)) _ _
        (homPresℤ· (L.Target.up 23) x (pos 2) ∙ kill _ ∙ sym (pres1 (snd (L.Target.adj 23))))
