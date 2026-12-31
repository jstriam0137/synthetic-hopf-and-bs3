{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventhRimExtension where

-- The suspension of the ternary line on S⁵ and a single
-- primitive rim value account for all 3-primary classes on S⁷.
-- Triple the rim and only the lower line remains.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import PrimaryHeight using (powers)
open import ChosenCharts using (C)

private module CyclicSecondaryExtension where
  -- A cyclic relative direction yields a single generator modulo
  -- the bottom image. Work in the quotient only for the comparison,
  -- then lift the resulting expression back to the original group.
  open import Cubical.Foundations.Equiv using (invEq)
  open import Cubical.Data.Nat using (ℕ; suc; _·_)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse)
  open IsGroupHom

  import Cubical.HITs.SetQuotients as SQ
  open import StemSeven.JamesResidual using (module Cokernel)
  import CyclicSecondaryImage
  import TorsionLifts

  module At {K G V H X : Group₀} (c : Comm H) (δ : GroupHom K G) (r : GroupHom K H)
    (f : GroupHom X H) (d : ℕ) (zero : (y : fst K) → isInKer δ y → isInIm f (pos d ℤ[ H ]· fst r y)) where
    private
      module A = GroupStr (snd K)
      module B = GroupStr (snd G)
      module D = GroupStr (snd H)
      module Q = Cokernel f c
      module J = GroupStr (snd Q.Q)
      q = Q.project
      t = compGroupHom r q

      abstract
        comm : Comm Q.Q
        comm = SQ.elimProp2 (λ _ _ → J.is-set _ _) λ x y → cong (fst q) (c x y)

        kill : (y : fst K) → isInKer δ y → Period d Q.Q (fst t y)
        kill y u = sym (homPresℤ· q (fst r y) (pos d)) ∙ Q.kills _ (zero y u)

        read : (x y : fst H) → fst q y ≡ fst q x →
          T.∥ Σ[ v ∈ fst X ] (fst f v D.· y) ≡ x ∥₁
        read x y p = T.map (λ { (v , e) → v , cong (D._· y) e
          ∙ sym (D.·Assoc x (D.inv y) y) ∙ cong (x D.·_) (D.·InvL y) ∙ D.·IdR _ })
          (Q.kernel (x D.· D.inv y) (pres· (snd q) _ _ ∙ cong₂ J._·_ (sym p)
            (presinv (snd q) y) ∙ J.·InvR _))

      module Image = CyclicSecondaryImage.At {V = V} comm δ t d kill

    module Via (b : GroupHom V G) (m : ℕ) (z : fst V)
      (y : fst K) (e : fst δ y ≡ fst b (pos m ℤ[ V ]· z)) where
      x = pos d ℤ[ H ]· fst r y
      private module I = Image.Via b m z y e

      abstract
        span : (l : ℕ) (chart : GroupEquiv (C (suc l)) V) → z ≡ Chart.generator l V chart →
          (n : ℕ) → Inverse n (d · m) → (a j : ℕ) → Inverse a j →
          ((u : fst G) → isInIm b (pos j ℤ[ G ]· u)) →
          (u : fst H) → Period n H u → TorsionLifts.Lift a r u →
          T.∥ Σ[ k ∈ ℕ ] Σ[ v ∈ fst X ] (fst f v D.· (pos k ℤ[ H ]· x)) ≡ u ∥₁
        span l chart gen n unit a j back cover u per lifts = T.rec T.squash₁ (λ { (k , p) →
          T.map (k ,_) (read u _ (homPresℤ· q x (pos k) ∙ cong (pos k ℤ[ Q.Q ]·_)
            (homPresℤ· q (fst r y) (pos d)) ∙ p)) })
          (I.span l chart gen n unit (fst q u) (send {n = n} q u per)
            (T.map (λ { (w , order , h) → w , cong (fst q) h , hit w order }) lifts))
          where
          hit : (w : fst K) → Period a K w → isInIm b (fst δ w)
          hit w order = T.map (λ { (v , p) → pos (fst back) ℤ[ V ]· v ,
            homPresℤ· b v (pos (fst back)) ∙ cong (pos (fst back) ℤ[ G ]·_) p
              ∙ snd back G _ (send {n = a} δ w order) }) (cover _)

open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import RelativeMultiple using (Killed)
open import SixthStageBottom using (Span; X; E; i)
open import SixthRimReadout using (K; F)
open import SixthTernaryRim using (J₂; Axis)
open import SeventhRimObstruction using (G; E₆; r; module R; Marked) renaming (i to j)

import TorsionLifts
open IsGroupHom

c = π'-comm 23 {A = S₊∙ 7}
module B = Torsion X (π'-comm 21 {A = S₊∙ 5}) 3
inc : GroupHom B.group X
inc = fst , makeIsGroupHom (λ _ _ → refl)
E² = compGroupHom E E₆
f = compGroupHom inc E²
module H = GroupStr (snd G)
Generated : fst G → Type₀
Generated a = (x : fst G) → Period 27 G x →
  T.∥ Σ[ k ∈ ℕ ] Σ[ v ∈ fst B.group ] (fst f v H.· (pos k ℤ[ G ]· a)) ≡ x ∥₁

module Given
  (δ : GroupHom J₂ F) (exact : (x : fst J₂) → isInKer δ x → isInIm j x)
  (bottom : Span) (small : Killed 24 X) (e : GroupEquiv (C 240) K)
  (lifts : (x : fst G) → Period 27 G x → TorsionLifts.Lift 81 r x) where
  private module A = Chart 239 K e
  σ = A.generator
  α = pos 80 ℤ[ K ]· σ

  abstract
    zero : (y : fst J₂) → isInKer δ y → isInIm f (pos 32 ℤ[ G ]· fst r y)
    zero y u = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (x , q) → (pos 8 ℤ[ X ]· x , sym (multiply X x 3 8) ∙ small x) ,
        homPresℤ· E² x (pos 8) ∙ cong (pos 8 ℤ[ G ]·_)
          (sym (R.realize-bottom (fst E x)) ∙ cong (fst r)
            (q ∙ cong (pos 4 ℤ[ J₂ ]·_) t) ∙ homPresℤ· r y (pos 4))
          ∙ sym (multiply G (fst r y) 8 4) }) (bottom v) }) (exact y u)

  private module Via = CyclicSecondaryExtension.At {V = K} c δ r f 32 zero

  module At (v : Axis) (cov : Marked v) (y : fst J₂) (t : fst δ y ≡ fst (π'∘∙Hom 22 v) α) where
    a = pos 32 ℤ[ G ]· fst r y
    private module L = Via.Via (π'∘∙Hom 22 v) 80 σ y t

    abstract
      triple : isInIm f (pos 3 ℤ[ G ]· a)
      triple = subst (isInIm f) (cong (pos 32 ℤ[ G ]·_) (homPresℤ· r y (pos 3))
        ∙ powers G (fst r y) 32 3) (zero _ (homPresℤ· δ y (pos 3)
          ∙ cong (pos 3 ℤ[ F ]·_) t ∙ send {n = 3} (π'∘∙Hom 22 v) α
            (sym (multiply K σ 3 80) ∙ A.period σ)))

      nine : Period 9 G a
      nine = multiply G a 3 3 ∙ T.rec (H.is-set _ _) (λ { (w , u) →
        cong (pos 3 ℤ[ G ]·_) (sym u) ∙ send {n = 3} E² (fst w) (snd w) }) triple

      generates : Generated a
      generates x u = L.span 239 e refl 27 (inverse 27 2560 16 1517 refl)
        81 32 (inverse 81 32 38 15 refl) cov x u (lifts x u)
