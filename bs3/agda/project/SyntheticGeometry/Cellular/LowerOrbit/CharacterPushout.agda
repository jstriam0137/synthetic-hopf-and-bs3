{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.Cellular.LowerOrbit.CharacterPushout where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupStr; AbGroup→Group; Group→AbGroup)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.Homotopy.Group.Base using (πGr; πFun; πHom; π-comm)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout.Base as P
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.MayerVietorisNull as MV
import SyntheticGeometry.Cellular.LowerOrbit.CharacterRealization as R
import SyntheticGeometry.Cellular.LowerOrbit.CharacterComparison as C
import SyntheticGeometry.Cellular.LowerOrbit.LoopCharacterProduct as M
import SyntheticGeometry.Cellular.LowerOrbit.SecondExactness as E

private
  variable
    ℓJ ℓU ℓV ℓL ℓT ℓX ℓY ℓZ : Level

pi-comp : {X : Pointed ℓX} {Y : Pointed ℓY} {Z : Pointed ℓZ}
  (f : X →∙ Y) (g : Y →∙ Z) (x : fst (πGr 0 X))
  → πFun 0 (g ∘∙ f) x ≡ πFun 0 g (πFun 0 f x)
pi-comp f g = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
  (λ p → cong ST.∣_∣₂ (Ω→∘ g f p))

leg : {X : Pointed ℓX} {Y : Pointed ℓY} {Z : Pointed ℓZ}
  → isConnected 2 (typ X) → isGroupoid (typ Z)
  → (w : X →∙ Y) (k h : Y →∙ Z)
  → ((x : fst (πGr 0 X)) → πFun 0 k (πFun 0 w x) ≡ πFun 0 h (πFun 0 w x))
  → (x : typ X) → fst k (fst w x) ≡ fst h (fst w x)
leg connected groupoid w k h equation =
  R.equal-maps connected groupoid (k ∘∙ w) (h ∘∙ w)
    (λ x → pi-comp w k x ∙ equation x ∙ sym (pi-comp w h x))

loop-coefficient : (Z : Pointed ℓZ) → AbGroup ℓZ
loop-coefficient Z = Group→AbGroup (πGr 0 (Ω Z)) (π-comm 0 {A = Z})

module Diagram {J : Type ℓJ} {U : Type ℓU} {V : Type ℓV}
  {L : Type ℓL} {T : Type ℓT} (u : J → U) (v : J → V)
  (j : J) (l : P.Pushout u v → L) (r : P.Pushout u v → T) where

  E : Type (ℓ-max ℓJ (ℓ-max ℓU ℓV))
  E = P.Pushout u v
  base : E
  base = P.inl (u j)
  J∙ : Pointed ℓJ
  J∙ = J , j
  U∙ : Pointed ℓU
  U∙ = U , u j
  V∙ : Pointed ℓV
  V∙ = V , v j
  E∙ : Pointed (ℓ-max ℓJ (ℓ-max ℓU ℓV))
  E∙ = E , base
  L∙ : Pointed ℓL
  L∙ = L , l base
  T∙ : Pointed ℓT
  T∙ = T , r base

  iu : U∙ →∙ E∙
  iu = P.inl , refl
  iv : V∙ →∙ E∙
  iv = P.inr , sym (P.push j)
  ju : J∙ →∙ U∙
  ju = u , refl
  jv : J∙ →∙ V∙
  jv = v , refl
  lp : E∙ →∙ L∙
  lp = l , refl
  rp : E∙ →∙ T∙
  rp = r , refl

  square : iu ∘∙ ju ≡ iv ∘∙ jv
  square = ΣPathP (refl , sym (lUnit refl))
    ∙ (λ i → (λ x → P.push x i) , (λ k → P.push j (i ∧ ~ k)))
    ∙ ΣPathP (refl , lUnit (sym (P.push j)))

  CharacterLifting : (ℓC : Level)
    → Type (ℓ-max ℓJ (ℓ-max ℓU (ℓ-max ℓV
      (ℓ-max ℓL (ℓ-max ℓT (ℓ-suc ℓC))))))
  CharacterLifting ℓC = (B : AbGroup ℓC)
    (a : GroupHom (πGr 0 U∙) (AbGroup→Group B))
    (b : GroupHom (πGr 0 V∙) (AbGroup→Group B))
    → ((q : fst (πGr 0 J∙)) → fst a (πFun 0 ju q) ≡ fst b (πFun 0 jv q))
    → PT.∥ (Σ[ p ∈ (GroupHom (πGr 0 L∙) (AbGroup→Group B)
                    × GroupHom (πGr 0 T∙) (AbGroup→Group B)) ]
        (((x : fst (πGr 0 U∙)) → fst a x ≡ AbGroupStr._+_ (snd B)
           (fst (fst p) (πFun 0 lp (πFun 0 iu x)))
           (fst (snd p) (πFun 0 rp (πFun 0 iu x))))
        × ((x : fst (πGr 0 V∙)) → fst b x ≡ AbGroupStr._+_ (snd B)
           (fst (fst p) (πFun 0 lp (πFun 0 iv x)))
           (fst (snd p) (πFun 0 rp (πFun 0 iv x)))))) ∥₁

  module Topology (connectedJ : isConnected 2 J) (connectedU : isConnected 2 U)
    (connectedV : isConnected 2 V) (connectedL : isConnected 2 L)
    (connectedT : isConnected 2 T) where

    abstract
      splitting : {ℓC : Level} → CharacterLifting ℓC
        → (Z : Pointed ℓC) → isConnected 2 (typ (Ω Z)) → isGroupoid (typ (Ω Z))
        → (k : E → typ (Ω Z)) → PT.∥ E.Diagram.Splitting u v l r Z k ∥₁
      splitting {ℓC = ℓC} algebra Z connected groupoid k =
        PT.rec PT.squash₁ at-base
          (D.inhabited (isConnectedPath 1 connected (k base) refl))
        where
        open GroupStr (snd (πGr 0 (Ω Z))) using (_·_)
  
        at-base : k base ≡ refl → PT.∥ E.Diagram.Splitting u v l r Z k ∥₁
        at-base point-path = PT.rec PT.squash₁ choose (algebra (loop-coefficient Z) a b compatible)
          where
          kp : E∙ →∙ Ω Z
          kp = k , point-path
          a : GroupHom (πGr 0 U∙) (πGr 0 (Ω Z))
          a = compGroupHom (πHom 0 iu) (πHom 0 kp)
          b : GroupHom (πGr 0 V∙) (πGr 0 (Ω Z))
          b = compGroupHom (πHom 0 iv) (πHom 0 kp)
          compatible : (q : fst (πGr 0 J∙)) → fst a (πFun 0 ju q) ≡ fst b (πFun 0 jv q)
          compatible q = cong (πFun 0 kp)
            (sym (pi-comp ju iu q) ∙ cong (λ f → πFun 0 f q) square ∙ pi-comp jv iv q)
  
          choose : (Σ[ p ∈ (GroupHom (πGr 0 L∙) (πGr 0 (Ω Z))
                             × GroupHom (πGr 0 T∙) (πGr 0 (Ω Z))) ]
            (((x : fst (πGr 0 U∙)) → fst a x ≡
                fst (fst p) (πFun 0 lp (πFun 0 iu x)) · fst (snd p) (πFun 0 rp (πFun 0 iu x)))
            × ((x : fst (πGr 0 V∙)) → fst b x ≡
                fst (fst p) (πFun 0 lp (πFun 0 iv x)) · fst (snd p) (πFun 0 rp (πFun 0 iv x)))))
            → PT.∥ E.Diagram.Splitting u v l r Z k ∥₁
          choose ((s , g) , alongU , alongV) = PT.map
            (λ equality → (λ x → sym (fst sf x)) , fst gf , λ e → cong (λ f → f e) equality)
            (C.comparison u v j connectedJ Z groupoid k (fst target)
              (leg connectedU groupoid iu kp target
                (λ x → alongU x ∙ sym (target-character (πFun 0 iu x))))
              (leg connectedV groupoid iv kp target
                (λ x → alongV x ∙ sym (target-character (πFun 0 iv x)))))
            where
            first-realization : Σ[ f ∈ (L∙ →∙ Ω Z) ]
              ((p : fst (πGr 0 L∙)) → πFun 0 f p ≡ fst s p)
            first-realization = R.realize L∙ (Ω Z) connectedL groupoid s
            second-realization : Σ[ f ∈ (T∙ →∙ Ω Z) ]
              ((p : fst (πGr 0 T∙)) → πFun 0 f p ≡ fst g p)
            second-realization = R.realize T∙ (Ω Z) connectedT groupoid g
            sf : L∙ →∙ Ω Z
            sf = fst first-realization
            gf : T∙ →∙ Ω Z
            gf = fst second-realization
            target : E∙ →∙ Ω Z
            target = M.pair (sf ∘∙ lp) (gf ∘∙ rp)
            target-character : (e : fst (πGr 0 E∙))
              → πFun 0 target e ≡ fst s (πFun 0 lp e) · fst g (πFun 0 rp e)
            target-character e = M.on-pi (sf ∘∙ lp) (gf ∘∙ rp) e
              ∙ cong₂ _·_ (pi-comp lp sf e ∙ snd first-realization (πFun 0 lp e))
                  (pi-comp rp gf e ∙ snd second-realization (πFun 0 rp e))

    second : {ℓC : Level} → CharacterLifting ℓC
      → (G : AbGroup ℓC) → MV.Tests.LoopRestrictionsSurject l r base (EM G 2)
    second algebra G z = splitting algebra (EM G 2 , z)
      (isConnectedPath 2 (isConnectedEM {G' = G} 2) z z) (hLevelEM G 2 z z)
