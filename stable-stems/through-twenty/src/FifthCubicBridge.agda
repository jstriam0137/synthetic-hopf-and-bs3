{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthCubicBridge where

-- Compare J₂(S⁴) with the homotopy fibre of the third power map.
-- In degree eleven the cokernel is 3-divisible. In degree eighteen
-- the kernel is 3-divisible. No rational comparison is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.JamesReading using (module M)
open import HopfKernel.AttachmentKernel using (post-injective)
open import FifthCubicInvariant using (James; Agreement)
open import FifthCubicFibre using (Over; section; high; module At)
import TorsionLifts
open import RelativeMultiple using (Divisible)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

module On (h : James) (a : Agreement h) where
  module A = At h a
  Base : Over h → Type₀
  Base s = PathP (λ i → fst h (snd M.read i) ≡ refl) (s (pt M.stage)) (snd h)

  abstract
    marked : T.∥ Σ[ s ∈ Over h ] Base s ∥₁
    marked = T.rec T.squash₁ (λ s → T.map (s ,_)
      (Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedSubtr 1 10
        (isConnectedPathP 11 {A = λ i → fst h (snd M.read i) ≡ refl}
          (isConnectedPath 12 high _ _) (s (pt M.stage)) (snd h)))))) (section h)

  module By (s : Over h) (e : Base s) where
    module F = A.F s
    module J = A.Mark s (pt M.stage) (ΣPathP (snd M.read , e))
    module Q = J.Q
    j : M.stage →∙ F.fib
    j = J.j

    private
      agree : (fst , refl) ∘∙ j ≡ M.read
      agree = ΣPathP (refl , sym (rUnit (snd M.read)))

    abstract
      same : (n : ℕ) (x : fst (π'Gr n M.stage)) →
        fst (F.fib→A n) (fst (Q.A→B n) x) ≡ fst (π'∘∙Hom n M.read) x
      same n = S.elim (λ _ → S.isSetPathImplicit) λ u → cong S.∣_∣₂
        (sym (∘∙-assoc (fst , refl) j u) ∙ cong (_∘∙ u) agree)

      onto : (x : π' 10 Q.fib) → isInIm (Q.B→fib 9) x
      onto x = Q.Ker-fib→A⊂Im-B→fib 9 x (post-injective 9 M.read M.read-connected (fst (Q.fib→A 9) x)
        (sym (same 9 (fst (Q.fib→A 9) x)) ∙ cong (fst (F.fib→A 9))
          (Q.Im-fib→A⊂Ker-A→B 9 (fst (Q.fib→A 9) x) T.∣ x , refl ∣₁)
          ∙ pres1 (snd (F.fib→A 9))))

    H = π'Gr 10 F.fib
    module G = GroupStr (snd H)
    d = Q.B→fib 9
    D = π'Gr 9 Q.fib
    module K = GroupStr (snd D)

    abstract
      cokernel-at : (m : ℕ) → Divisible m D → (x : fst H) → T.∥ Σ[ u ∈ π' 11 M.stage ] Σ[ v ∈ fst H ]
        fst (Q.A→B 10) u ≡ (x G.· G.inv (pos m ℤ[ H ]· v)) ∥₁
      cokernel-at m divide x = T.rec T.squash₁ (λ { (z , p) → T.rec T.squash₁
        (λ { (v , q) → T.map (λ { (u , r) → u , v , r })
          (Q.Ker-B→fib⊂Im-A→B 9 (x G.· G.inv (pos m ℤ[ H ]· v)) (kill v (cong (pos m ℤ[ D ]·_) q ∙ p))) })
          (onto z) }) (divide (fst d x))
        where
        kill : (v : fst H) → pos m ℤ[ D ]· fst d v ≡ fst d x →
          isInKer d (x G.· G.inv (pos m ℤ[ H ]· v))
        kill v p = pres· (snd d) x _ ∙ cong (fst d x K.·_) (presinv (snd d) _
          ∙ cong K.inv (homPresℤ· d v (pos m) ∙ p)) ∙ K.·InvR _

      cokernel : (x : fst H) → T.∥ Σ[ u ∈ π' 11 M.stage ] Σ[ v ∈ fst H ]
        fst (Q.A→B 10) u ≡ (x G.· G.inv (pos 3 ℤ[ H ]· v)) ∥₁
      cokernel = cokernel-at 3 J.divide-ten

      divide-nine : Divisible 9 D
      divide-nine x = T.rec T.squash₁ (λ { (v , t) → T.map
        (λ { (w , l) → w , multiply D w 3 3 ∙ cong (pos 3 ℤ[ D ]·_) l ∙ t })
        (J.divide-ten v) }) (J.divide-ten x)

      kernel : (x : π' 18 M.stage) → isInKer (Q.A→B 17) x →
        T.∥ Σ[ u ∈ π' 18 M.stage ] pos 3 ℤ[ π'Gr 17 M.stage ]· u ≡ x ∥₁
      kernel = TorsionLifts.kernel (Q.A→B 17) 3 (J.divides 14 0 refl)
