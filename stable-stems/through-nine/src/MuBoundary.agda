{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuBoundary where

-- The two low-degree facts about a James fibre needed to test μ₃.
-- The bottom map preserves elements of order four. A double in
-- π₈(S⁵) killed by two comes from the James map.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (five-two; six-two; seven-three; third-stem)
open import FibreCohomology using (down)
open import LoopDetection using (Mod)
open import NineGeometric using (adj)
import JamesTest
import JamesFibreComparison as J
import JamesConnectivity
import NineJamesHalves
import NineJamesDetection

private
  open IsGroupHom
  B = π'Gr 5 (S₊∙ 2)
  U = π'Gr 6 (Ω (S₊∙ 5))
  module Target = Chart 23 U (compGroupEquiv (third-stem 0) (GroupIso→GroupEquiv (adj 6 3)))

  abstract
    coprime : (D : Group₀) (x : fst D) → pos 2 ℤ[ D ]· x ≡ GroupStr.1g (snd D)
      → pos 3 ℤ[ D ]· x ≡ GroupStr.1g (snd D) → x ≡ GroupStr.1g (snd D)
    coprime D x t u = sym (snd (inverse 2 3 1 1 refl) D x t)
      ∙ cong (pos 1 ℤ[ D ]·_) u ∙ rUnitℤ· D (pos 1)

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module L = J.On h p
  module G = L.G
  module F = L.C.F
  D = π'Gr 5 F.fib
  j = G.A→B 5
  private
    V = π'Gr 4 G.fib
    W = π'Gr 5 G.fib
    d = G.B→fib 4
    i = G.fib→A 5
    q = F.fib→A 5
    β = F.B→fib 5
    module Detect = NineJamesDetection.For G.fib (JamesConnectivity.On.connected-four h p)

    abstract
      acyclic : Mod 2 G.fib 6
      acyclic A two = down A 6 (down A 7 (down A 8 (down A 9 (down A 10
        (NineJamesHalves.On.acyclic h p A two)))))

      half : (x : fst V) → T.∥ Σ[ v ∈ fst V ] pos 2 ℤ[ V ]· v ≡ x ∥₁
      half = Detect.halves 2 (λ A two → down A 5 (acyclic A two))

      quarter : (x : fst W) → T.∥ Σ[ v ∈ fst W ] pos 4 ℤ[ W ]· v ≡ x ∥₁
      quarter x = T.rec T.squash₁ (λ { (v , e) → T.map (λ { (w , r) → w ,
        multiply W w 2 2 ∙ cong (pos 2 ℤ[ W ]·_) r ∙ e }) (Detect.halves 3 acyclic v) })
        (Detect.halves 3 acyclic x)

      odd-kernel : (x : fst B) → isInKer j x → pos 3 ℤ[ B ]· x ≡ 1π' 6
      odd-kernel x e = T.rec (S.squash₂ _ _) (λ { (v , p) → T.rec (S.squash₂ _ _)
        (λ { (w , r) → cong (pos 3 ℤ[ B ]·_) (sym p ∙ cong (fst i) (sym r) ∙ homPresℤ· i w (pos 4))
          ∙ sym (multiply B (fst i w) 3 4) ∙ Chart.period 11 B six-two _ }) (quarter v) })
        (G.Ker-A→B⊂Im-fib→A 5 x e)

      onto : (x : fst V) → isInIm d x
      onto x = G.Ker-fib→A⊂Im-B→fib 4 x (T.rec (S.squash₂ _ _) (λ { (y , e) →
        cong (fst (G.fib→A 4)) (sym e) ∙ homPresℤ· (G.fib→A 4) y (pos 2)
        ∙ Chart.period 1 _ five-two _ }) (half x))

      forty-eight : Exponent 48 D
      forty-eight x = multiply D x 24 2 ∙ T.rec (S.squash₂ _ _) (λ { (u , e) →
        cong (pos 24 ℤ[ D ]·_) (sym e) ∙ sym (homPresℤ· β u (pos 24))
        ∙ cong (fst β) (Target.period u) ∙ pres1 (snd β) })
        (F.Ker-fib→A⊂Im-B→fib 5 _ (homPresℤ· q x (pos 2)
          ∙ Chart.period 1 _ (compGroupEquiv seven-three (GroupIso→GroupEquiv (adj 5 1))) _))

      divide-sixteen : (x : fst V) → T.∥ Σ[ y ∈ fst D ] pos 16 ℤ[ V ]· fst d y ≡ x ∥₁
      divide-sixteen x = T.rec T.squash₁ (λ { (b , e) → T.rec T.squash₁ (λ { (c , f) →
        T.rec T.squash₁ (λ { (l , g) → T.rec T.squash₁ (λ { (m , k) → T.map
          (λ { (y , s) → y , cong (pos 16 ℤ[ V ]·_) s ∙ multiply V m 8 2
            ∙ cong (pos 8 ℤ[ V ]·_) k ∙ multiply V l 4 2 ∙ cong (pos 4 ℤ[ V ]·_) g
            ∙ multiply V c 2 2 ∙ cong (pos 2 ℤ[ V ]·_) f ∙ e }) (onto m) })
          (half l) }) (half c) }) (half b) }) (half x)

      bottom : (x : fst D) → isInIm j (pos 3 ℤ[ D ]· x)
      bottom x = G.Ker-B→fib⊂Im-A→B 4 _ (homPresℤ· d x (pos 3)
        ∙ T.rec (S.squash₂ _ _) (λ { (y , e) → cong (pos 3 ℤ[ V ]·_) (sym e)
          ∙ sym (multiply V (fst d y) 3 16) ∙ sym (homPresℤ· d y (pos 48))
          ∙ cong (fst d) (forty-eight y) ∙ pres1 (snd d) }) (divide-sixteen (fst d x)))

      thirty-six : Exponent 36 D
      thirty-six x = multiply D x 12 3 ∙ T.rec (S.squash₂ _ _) (λ { (z , e) →
        cong (pos 12 ℤ[ D ]·_) (sym e) ∙ sym (homPresℤ· j z (pos 12))
          ∙ cong (fst j) (Chart.period 11 B six-two z) ∙ pres1 (snd j) }) (bottom x)

  abstract
    survives : (x : fst B) → ¬ (pos 2 ℤ[ B ]· x ≡ 1π' 6) → pos 4 ℤ[ B ]· x ≡ 1π' 6
      → ¬ (pos 2 ℤ[ D ]· fst j x ≡ 1π' 6)
    survives x nz e p = nz (coprime B (pos 2 ℤ[ B ]· x) (sym (multiply B x 2 2) ∙ e)
      (odd-kernel _ (homPresℤ· j x (pos 2) ∙ p)))

    hit : (y : fst U) → pos 4 ℤ[ U ]· y ≡ 1π' 7 → isInIm (F.A→B 6) (pos 2 ℤ[ U ]· y)
    hit y k = F.Ker-B→fib⊂Im-A→B 5 _ (coprime D (fst β (pos 2 ℤ[ U ]· y))
      (sym (homPresℤ· β _ (pos 2)) ∙ cong (fst β) (sym (multiply U y 2 2) ∙ k) ∙ pres1 (snd β))
      (cong (pos 3 ℤ[ D ]·_) (homPresℤ· β y (pos 2)
        ∙ cong (pos 2 ℤ[ D ]·_) (cong (fst β) (sym e) ∙ homPresℤ· β z (pos 6)))
        ∙ cong (pos 3 ℤ[ D ]·_) (sym (multiply D (fst β z) 2 6))
        ∙ sym (multiply D (fst β z) 3 12) ∙ thirty-six _))
      where
      z : fst U
      z = fst (Target.divide 3 6 refl y k)
      e : pos 6 ℤ[ U ]· z ≡ y
      e = snd (Target.divide 3 6 refl y k)
