{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineJamesBound where

-- A power-of-two annihilator makes the EHP comparison exact at
-- π₁₂(S³). Both the image and the kernel then have at most two values.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom; idGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.CircleExponents using (Exponent)
open import StemThree.FiniteFamilyBound using (Bound; source-bound; isPropBound)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemThree.GroupImageBound as Image
open import UnstableClient using (twelve-five)
open import LowClassification using (eleven-two)
open import NineGeometric using (A; U; adj)
import NineGeometric as Geo
open import NineGeometricKernel public using (B; E)
import NineGeometricKernel as Kernel
import NineGeometricLift as Higher
import NineJamesHalves as Halves
import JamesTest
import StemSeven.RimRunJames as Pairs

open import NineJamesRange public using (pow2)
open IsGroupHom

module On (h : JamesTest.James) (p : JamesTest.Agreement h)
  (n : ℕ) (kill : Exponent (pow2 n) A) where
  open Geo.On h p using (H)
  open Halves.On h p using (module G; module F; D; V; d; lift-half)
  private
    module V = GroupStr (snd V)
    module X = GroupStr (snd A)
    loop = adj 10 1
    loop' = adj 10 3
    q = F.fib→A 10
    j = G.A→B 10

  open NineJamesRange.Target A U (π'-comm 10 {A = S₊∙ 5}) twelve-five H n kill public
    using (image-two; image)

  private
    abstract
      -- The next James homomorphism is onto, so the projection out
      -- of the fibre reflects zero. Thus D inherits the annihilator.
      exponent : Exponent (pow2 n) D
      exponent y = Higher.On.faithful h p _ (homPresℤ· q y k
        ∙ cong (k ℤ[ π'Gr 10 (Ω (S₊∙ 3)) ]·_) (sym (Iso.sec (fst loop) (fst q y)))
        ∙ sym (homPresℤ· (GroupIso→GroupHom loop) (Iso.inv (fst loop) (fst q y)) k)
        ∙ cong (Iso.fun (fst loop)) (kill _) ∙ pres1 (snd loop))
        where
        k : ℤ
        k = pos (pow2 n)

      -- Repeated halving inside the image of the boundary.
      iterate : (r : ℕ) (y : fst D) →
        T.∥ Σ[ w ∈ fst D ] pos (pow2 r) ℤ[ V ]· fst d w ≡ fst d y ∥₁
      iterate zero y = T.∣ y , V.·IdR _ ∣₁
      iterate (suc r) y = T.rec T.squash₁ (λ { (v , e) →
        T.map (λ { (w , t) → w , multiply V (fst d w) 2 (pow2 r)
          ∙ cong (pos 2 ℤ[ V ]·_) t ∙ e }) (iterate r v) }) (lift-half y)

  abstract
    onto : (y : fst D) → isInIm j y
    onto y = G.Ker-B→fib⊂Im-A→B 9 y (T.rec (V.is-set _ _) (λ { (w , e) → sym e
      ∙ sym (homPresℤ· d w (pos (pow2 n))) ∙ cong (fst d) (exponent w)
      ∙ pres1 (snd d) }) (iterate n y))

    exact : (x : fst A) → isInKer H x → isInIm E x
    exact x e = T.rec T.squash₁ (λ { (y , r) → T.map (λ { (z , s) → z ,
      sym (Iso.ret (fst loop) (fst E z)) ∙ cong (Iso.inv (fst loop))
        (Kernel.On.triangle h p z ∙ cong (fst q) s ∙ r) ∙ Iso.ret (fst loop) x }) (onto y) })
      (F.Ker-A→B⊂Im-fib→A 10 (Iso.fun (fst loop) x)
        (sym (Iso.sec (fst loop') _) ∙ cong (Iso.fun (fst loop')) e ∙ pres1 (snd loop')))

    double : (x : fst A) → isInKer H x → pos 2 ℤ[ A ]· x ≡ X.1g
    double x e = T.rec (X.is-set _ _) (λ { (z , r) →
      cong (pos 2 ℤ[ A ]·_) (sym r) ∙ sym (homPresℤ· E z (pos 2))
        ∙ cong (fst E) (Chart.period 1 B eleven-two z) ∙ pres1 (snd E) }) (exact x e)

    fourth : Exponent 4 A
    fourth x = multiply A x 2 2 ∙ double _ (homPresℤ· H x (pos 2) ∙ image-two x)

    four : Bound 4 (fst A)
    four = Image.extension-from-lift idGroupHom H
      {m = 2} {n = 2} (fst E) image exact
      (source-bound (fst E) (Chart.bound 1 B eleven-two))

abstract
  bound : (n : ℕ) → Exponent (pow2 n) A → Bound 4 (fst A)
  bound n kill = T.rec (isPropBound 4 (fst A)) (λ { (h , p) → On.four h p n kill }) Pairs.extension
