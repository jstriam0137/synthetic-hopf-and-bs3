{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenthSixComplete where

-- The ν³ and ση² lifts force the James boundary to be supported
-- exactly on μ. Both lifts become trivial after stabilization.
open import Cubical.Foundations.Prelude hiding (Cube; lift)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; invGroupEquiv; compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import SuspensionComposition using (iterate)
open import SixHopfParity using (module L)
open import FourteenthFiveDescent using (A; H; E₅; Y; module On)
open import SplitKernel using (C₂; Klein; Cube; a₁; a₂; a₃)
open import FifthKernelMark using (a; killed)
import FifthWhiteheadNonzero
import MuClassification as M
import MuProduct as Mu
import NineClassification as N
import SixJames
import SixFourthFibre
import FourteenthSixCube as Q
import JamesCorrection
open IsGroupHom

up = iterate 19 5 10
Axis : SixJames.James → Type₀
Axis h = T.∥ Σ[ v ∈ fst A ] (fst (H h) v ≡ Mu.σ·η²) × isInKer up v ∥₁

module At (h : SixJames.James) (p : SixJames.Agreement h) (axis : Axis h) where
  module S = SixFourthFibre.On h p
  module Low = L.With h S.D.j (λ _ → refl) 17
  K = π'Gr 17 S.F.fib
  d = compGroupHom (L.Target.down 18) (S.F.B→fib 17)
  module X = GroupStr (snd K)
  module C = GroupStr (snd C₂)
  module Correct = JamesCorrection.At (H h) Q.up Mu.ν³ (Q.On.realize h p)
  abstract
    zero : (x : fst A) → isInKer d (fst (H h) x)
    zero x = S.F.Im-A→B⊂Ker-B→fib 17 _ T.∣ fst (L.Source.down 18) x ,
      sym (Iso.ret (fst (L.Target.adj 18)) _) ∣₁

    live : T.∥ Σ[ y ∈ fst Y ] ¬ isInKer d y ∥₁
    live = T.map (λ { (v , t) → fst (L.Target.up 18) v , λ e →
      FifthWhiteheadNonzero.nonzero (S.mono {a} {1π' 18}
        (sym t ∙ cong (fst (S.F.B→fib 17)) (sym (Iso.ret (fst (L.Target.adj 18)) v))
          ∙ e ∙ sym (pres1 (snd S.i)))) })
      (S.F.Ker-fib→A⊂Im-B→fib 17 (fst S.i a)
        (Low.lower a ∙ cong (fst (L.Source.down 17)) killed ∙ pres1 (snd (L.Source.down 17))))

    erase : isInKer d Mu.ν³
    erase = T.rec (X.is-set _ _) (λ { (v , r , _) → cong (fst d) (sym r) ∙ zero v })
      (Q.On.realize h p)


    erase-σ : isInKer d Mu.σ·η²
    erase-σ = T.rec (X.is-set _ _) (λ { (v , r , _) → cong (fst d) (sym r) ∙ zero v }) axis

  module With (c : M.Candidate) where
    e = N.stable c
    read = fst (fst e)
    point : fst C₂ → fst Cube
    point k = (0 , tt) , (0 , tt) , k
    f = compGroupHom (GroupEquiv→GroupHom e) d
    coords = compGroupHom (H h) (GroupEquiv→GroupHom (invGroupEquiv e))
    flag : GroupHom A C₂
    flag = compGroupHom coords ((λ u → fst (snd u)) , makeIsGroupHom (λ _ _ → refl))

    private
      abstract
        first : (j k : fst C₂) → fst f ((0 , tt) , j , k) ≡ fst f (point k)
        first j k = ℤ/2-elim {A = λ b → fst f ((0 , tt) , b , k) ≡ fst f (point k)}
          refl (cong (fst f) (≡-× refl (≡-× refl (sym (C.·IdL k))))
            ∙ pres· (snd f) a₂ (point k)
            ∙ cong (X._· fst f (point k)) (cong (fst d) (Mu.sigma-axis c) ∙ erase-σ)
            ∙ X.·IdL _) j

        reduce : (u : fst Cube) → fst f u ≡ fst f (point (snd (snd u)))
        reduce (i , v) = ℤ/2-elim {A = λ k → fst f (k , v) ≡ fst f ((0 , tt) , v)}
          refl (cong (fst f) (≡-× refl (sym (GroupStr.·IdL (snd Klein) v)))
            ∙ pres· (snd f) a₁ ((0 , tt) , v)
            ∙ cong (X._· fst f ((0 , tt) , v)) (cong (fst d) (Mu.cube-axis c) ∙ erase)
            ∙ X.·IdL _) i ∙ first (fst v) (snd v)

    abstract
      detects : ¬ isInKer f a₃
      detects z = T.rec Empty.isProp⊥ (λ { (y , nz) → nz
        (cong (fst d) (sym (secEq (fst e) y)) ∙ reduce (invEq (fst e) y)
          ∙ ℤ/2-elim {A = λ k → isInKer f (point k)} (pres1 (snd f)) z
            (snd (snd (invEq (fst e) y)))) }) live

      plane : (x : fst A) → snd (snd (fst coords x)) ≡ C.1g
      plane x = ℤ/2-elim {A = λ k → isInKer f (point k) → k ≡ C.1g}
        (λ _ → refl) (λ t → Empty.rec (detects t)) (snd (snd (fst coords x)))
        (sym (reduce (fst coords x)) ∙ cong (fst d) (secEq (fst e) (fst (H h) x)) ∙ zero x)

      line : (x : fst A) → isInKer flag x → isInIm (compGroupHom E₅ Q.up) (fst Q.up x)
      line x r = Correct.Via.lift-value E₅ (On.exact h p) x T.∣ choose (fst (fst coords x))
        (cong read (≡-× refl (≡-× (sym r) (sym (plane x)))) ∙ secEq (fst e) _) ∣₁
        where
        choose : (i : fst C₂) → read (i , (0 , tt) , (0 , tt)) ≡ fst (H h) x →
          isInKer (H h) x ⊎ (fst (H h) x ≡ Mu.ν³)
        choose (0 , _) t = Sum.inl (sym t ∙ pres1 (snd e))
        choose (1 , _) t = Sum.inr (sym t ∙ Mu.cube-axis c)
        choose (2 , ()) t

      toggle : T.∥ Σ[ v ∈ fst A ] (fst flag v ≡ (1 , tt)) × isInKer up v ∥₁
      toggle = T.map (λ { (v , r , t) → v , cong (λ z → fst (snd z))
        (cong (invEq (fst e)) (r ∙ sym (Mu.sigma-axis c)) ∙ retEq (fst e) a₂) , t }) axis

    module Change = JamesCorrection.At flag up (1 , tt) toggle

    abstract
      lift : (x : fst A) → isInIm (compGroupHom E₅ up) (fst up x)
      lift x = T.rec T.squash₁ (λ { (y , r , t) → T.map
        (λ { (u , l) → u , cong (fst (iterate 23 9 6)) l ∙ t }) (line y r) })
        (Change.correct x T.∣ ℤ/2-elim {A = λ k → (k ≡ C.1g) ⊎ (k ≡ (1 , tt))}
          (Sum.inl refl) (Sum.inr refl) (fst flag x) ∣₁)

abstract
  descent : (h : SixJames.James) (p : SixJames.Agreement h) → Axis h →
    (x : fst A) → isInIm (compGroupHom E₅ up) (fst up x)
  descent h p axis x = T.rec T.squash₁ (λ c → At.With.lift h p axis c x) M.exists
